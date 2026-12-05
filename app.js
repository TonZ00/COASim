(() => {
  'use strict';
  const START_PC = 0x00400000;
  const REG_NAMES = ['zero','ra','sp','gp','tp','t0','t1','t2','s0','s1','a0','a1','a2','a3','a4','a5','a6','a7','s2','s3','s4','s5','s6','s7','s8','s9','s10','s11','t3','t4','t5','t6'];
  const ABI = Object.fromEntries(REG_NAMES.map((name, i) => [name, i]));
  ABI.fp = 8;
  const samples = {
    arithmetic: `# Basic arithmetic and logical operations\n# x5 = 21, x6 = 3, x7 = 24, x8 = 18\n# x13 = -3 after arithmetic shift\n\naddi x5, x0, 21\naddi x6, x0, 3\nadd  x7, x5, x6\nsub  x8, x5, x6\nand  x9, x5, x6\nor   x10, x5, x6\nxor  x11, x5, x6\naddi x12, x0, -48\nsrai x13, x12, 4\nsrli x14, x12, 4\nsll  x15, x5, x6\naddi a7, x0, 10\necall`,
    memory: `# Store a value, then load it back\n# The data address is a byte address.\n\naddi t0, x0, 42\naddi t1, x0, 256\nsw   t0, 0(t1)\nlw   t2, 0(t1)\naddi a7, x0, 10\necall`,
    loop: `# Sum integers from 1 through 5\n# Expected result: t2 = 15\n\naddi t0, x0, 1\naddi t1, x0, 6\naddi t2, x0, 0\nloop:\nadd  t2, t2, t0\naddi t0, t0, 1\nbne  t0, t1, loop\naddi a7, x0, 10\necall`
  };
  const $ = (id) => document.getElementById(id);
  const editor = $('codeEditor');
  const gutter = $('lineGutter');
  const regs = new Int32Array(32);
  let program = [];
  let labels = {};
  let memory = new Map();
  let pcIndex = 0;
  let cycle = 0;
  let retired = 0;
  let lastReg = -1;
  let alu = null;
  let runTimer = null;
  let history = [];
  let historyCursor = 0;
  let logEntries = [];
  let consoleLines = [];
  let currentBottom = 'listing';
  let currentInspector = 'registers';
  let lastErrorLine = -1;
  let toastTimer = null;

  function escapeHTML(value) { return String(value).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c])); }
  function hex(n, width = 8) { return '0x' + (n >>> 0).toString(16).padStart(width, '0'); }
  function signed(n) { return n | 0; }
  function regIndex(token, line) {
    const v = String(token).toLowerCase().trim();
    const m = v.match(/^x(\d{1,2})$/);
    if (m && Number(m[1]) >= 0 && Number(m[1]) <= 31) return Number(m[1]);
    if (Object.hasOwn(ABI, v)) return ABI[v];
    throw new Error(`Unknown register “${token}”`);
  }
  function splitArgs(s) { return s.split(',').map(x => x.trim()).filter(Boolean); }
  function parseNum(v) {
    const raw = String(v).trim().replace(/_/g, '');
    if (/^-?0x[\da-f]+$/i.test(raw)) return raw.startsWith('-') ? -parseInt(raw.slice(3), 16) : parseInt(raw, 16);
    if (/^-?\d+$/.test(raw)) return Number(raw);
    throw new Error(`Expected an integer, got “${v}”`);
  }
  function parseSource(src) {
    const rawLines = src.split(/\r?\n/), parsed = [], foundLabels = {};
    for (let lineNo = 0; lineNo < rawLines.length; lineNo++) {
      let text = rawLines[lineNo].replace(/(?:#|;|\/\/).*$/, '').trim();
      if (!text) continue;
      while (/^[\w.$]+\s*:/.test(text)) {
        const m = text.match(/^([\w.$]+)\s*:\s*/);
        const name = m[1];
        if (Object.hasOwn(foundLabels, name)) throw Object.assign(new Error(`Duplicate label “${name}”`), {line: lineNo});
        foundLabels[name] = parsed.length;
        text = text.slice(m[0].length).trim();
        if (!text) break;
      }
      if (!text) continue;
      if (text.startsWith('.')) {
        if (/^\.(?:text|globl|global|align|section|data|word|byte|string|asciz|zero)\b/i.test(text)) continue;
        throw Object.assign(new Error(`Unsupported directive “${text.split(/\s/)[0]}”`), {line: lineNo});
      }
      const m = text.match(/^([\w.]+)(?:\s+(.*))?$/);
      if (!m) throw Object.assign(new Error('Could not parse instruction'), {line: lineNo});
      parsed.push({op: m[1].toLowerCase(), args: splitArgs(m[2] || ''), text: text.replace(/\s+/g, ' '), line: lineNo});
    }
    return {instructions: parsed, labels: foundLabels};
  }
  function memOperand(v) {
    const m = v.match(/^\s*([-+]?(?:0x[\da-f]+|\d+))?\s*\(\s*([\w]+)\s*\)\s*$/i);
    if (!m) throw new Error(`Expected offset(register), got “${v}”`);
    return {offset: m[1] ? parseNum(m[1]) : 0, base: regIndex(m[2])};
  }
  function operandValue(v) { return /^-?(?:\d+|0x[\da-f]+)$/i.test(v) ? parseNum(v) : regs[regIndex(v)]; }
  const opcodeClasses = {add:'R',sub:'R',sll:'R',slt:'R',sltu:'R',xor:'R',srl:'R',sra:'R',or:'R',and:'R',addi:'I',slti:'I',sltiu:'I',xori:'I',ori:'I',andi:'I',slli:'I',srli:'I',srai:'I',lw:'I',sw:'S',beq:'B',bne:'B',blt:'B',bge:'B',bltu:'B',bgeu:'B',jal:'J',jalr:'I',lui:'U',auipc:'U',li:'pseudo',mv:'pseudo',nop:'pseudo',j:'pseudo',ret:'pseudo',ecall:'SYSTEM'};
  function makeEncoding(ins, index) {
    const opClass = opcodeClasses[ins.op] || '?';
    const operationId = Object.keys(opcodeClasses).indexOf(ins.op) >>> 0;
    // This compact word is a stable visualization aid, not a full ISA encoding.
    return {word: ((index & 0xfff) << 16 | (operationId & 0xff) << 8 | (opClass.charCodeAt(0) & 0xff)) >>> 0, opClass};
  }
  function assemble() {
    pauseRun();
    const source = editor.value;
    try {
      const result = parseSource(source);
      if (!result.instructions.length) throw Object.assign(new Error('No executable instructions found.'), {line: 0});
      for (const ins of result.instructions) {
        const op = ins.op, a = ins.args;
        if (!opcodeClasses[op]) throw Object.assign(new Error(`Unsupported instruction “${op}”`), {line: ins.line});
        const forms = {add:3,sub:3,and:3,or:3,xor:3,sll:3,srl:3,sra:3,slt:3,sltu:3,addi:3,andi:3,ori:3,xori:3,slti:3,sltiu:3,slli:3,srli:3,srai:3,lw:2,sw:2,beq:3,bne:3,blt:3,bge:3,bltu:3,bgeu:3,lui:2,auipc:2,jal:2,jalr:3,li:2,mv:2,nop:0,j:1,ret:0,ecall:0};
        if (forms[op] !== undefined && a.length !== forms[op]) throw Object.assign(new Error(`${op} expects ${forms[op]} operand${forms[op] === 1 ? '' : 's'}, got ${a.length}`), {line: ins.line});
        try {
          if (['add','sub','and','or','xor','sll','srl','sra','slt','sltu'].includes(op)) { regIndex(a[0], ins.line); regIndex(a[1], ins.line); if (!/^[x\w]+$/i.test(a[2])) throw new Error('Expected a register as the third operand'); regIndex(a[2], ins.line); }
          if (['addi','andi','ori','xori','slti','sltiu','slli','srli','srai','li'].includes(op)) { regIndex(a[0], ins.line); if (op === 'li') parseNum(a[1]); else { regIndex(a[1], ins.line); parseNum(a[2]); } }
          if (op === 'mv') { regIndex(a[0], ins.line); regIndex(a[1], ins.line); }
          if (op === 'lw' || op === 'sw') { regIndex(a[0], ins.line); memOperand(a[1]); }
          if (['beq','bne','blt','bge','bltu','bgeu'].includes(op)) { regIndex(a[0], ins.line); regIndex(a[1], ins.line); if (!Object.hasOwn(result.labels, a[2])) parseNum(a[2]); }
          if (op === 'j' && !Object.hasOwn(result.labels, a[0])) parseNum(a[0]);
          if (op === 'jal') { if (a.length === 1) { if (!Object.hasOwn(result.labels, a[0])) parseNum(a[0]); } else { regIndex(a[0], ins.line); if (!Object.hasOwn(result.labels, a[1])) parseNum(a[1]); } }
          if (op === 'lui' || op === 'auipc') { regIndex(a[0], ins.line); parseNum(a[1]); }
          if (op === 'jalr') { regIndex(a[0], ins.line); regIndex(a[1], ins.line); parseNum(a[2]); }
        } catch (e) { throw Object.assign(e, {line: ins.line}); }
      }
      program = result.instructions.map((ins, i) => ({...ins, encoding: makeEncoding(ins, i)}));
      labels = result.labels;
      resetMachine();
      $('statusBanner').className = 'status-banner';
      $('statusText').textContent = `Assembled successfully · ${program.length} instruction${program.length === 1 ? '' : 's'} ready to execute.`;
      $('statusDetail').textContent = 'PROGRAM ASSEMBLED';
      $('editorState').textContent = 'Assembly successful';
      $('listingCount').textContent = program.length;
      logEntries = [{cycle:0, text:`Assembly successful · ${program.length} instructions`, kind:'ok'}];
      renderAll();
      toast(`Assembled ${program.length} instructions`);
      return true;
    } catch (err) {
      program = []; labels = {}; clearMachine();
      const line = Number.isInteger(err.line) ? err.line : 0;
      lastErrorLine = line;
      $('statusBanner').className = 'status-banner error';
      $('statusText').textContent = `Assembly error · line ${line + 1}: ${err.message}`;
      $('statusDetail').textContent = 'FIX SOURCE TO CONTINUE';
      $('editorState').textContent = `Error on line ${line + 1}`;
      logEntries = [{cycle:0,text:`Line ${line + 1} · ${err.message}`,kind:'error'}];
      updateGutter(); renderAll();
      $('bottomContent').innerHTML = `<div class="diag-row" style="background:var(--red-bg);border-color:#f0d5d7;color:#a3424b"><b>Assembly error · line ${line + 1}</b><br>${escapeHTML(err.message)}</div>`;
      switchBottom('diagnostics');
      return false;
    }
  }
  function clearMachine() { regs.fill(0); regs[2] = 0x00010000; regs[3] = 0x00004000; memory = new Map(); pcIndex = 0; cycle = 0; retired = 0; lastReg = -1; alu = null; history = []; historyCursor = 0; consoleLines = []; }
  function stateSnapshot() { return {regs: Array.from(regs), memory: Array.from(memory.entries()), pcIndex, cycle, retired, lastReg, alu: alu && {...alu}, logEntries: logEntries.map(x=>({...x})), consoleLines:[...consoleLines]}; }
  function restore(s) { regs.set(s.regs); memory = new Map(s.memory); pcIndex=s.pcIndex; cycle=s.cycle; retired=s.retired; lastReg=s.lastReg; alu=s.alu&&{...s.alu}; logEntries=s.logEntries.map(x=>({...x})); consoleLines=[...s.consoleLines]; }
  function resetMachine() {
    pauseRun(); clearMachine();
    logEntries = [];
    if (program.length) history=[stateSnapshot()]; else history=[];
    historyCursor=0;
    if (program.length) { $('statusBanner').className='status-banner'; $('statusText').textContent=`Program reset · ${program.length} instruction${program.length===1?'':'s'} ready.`; $('statusDetail').textContent='PROGRAM ASSEMBLED'; }
    renderAll();
  }
  function regValue(token) { return regs[regIndex(token)]; }
  function writeReg(token, val) { const i=regIndex(token); if (i!==0) { regs[i]=signed(val); lastReg=i; } }
  function targetIndex(target) {
    if (Object.hasOwn(labels,target)) return labels[target];
    const n = parseNum(target);
    if (n >= START_PC && (n-START_PC)%4===0) return (n-START_PC)/4;
    if (n%4===0 && n/4 < program.length) return n/4;
    return pcIndex + (n >> 2);
  }
  function executeOne() {
    if (!program.length || pcIndex < 0 || pcIndex >= program.length) { finishProgram(); return false; }
    if (historyCursor < history.length-1) history = history.slice(0,historyCursor+1);
    const ins=program[pcIndex], index=pcIndex, beforePc=START_PC+4*index, a=ins.args, op=ins.op;
    let next=index+1, result=null, wrote=null, message=`${ins.text}`;
    try {
      const r=(i)=>regs[regIndex(a[i])], imm=(i)=>parseNum(a[i]);
      switch(op) {
        case 'add': result=r(1)+r(2); writeReg(a[0],result); break;
        case 'sub': result=r(1)-r(2); writeReg(a[0],result); break;
        case 'and': result=r(1)&r(2); writeReg(a[0],result); break;
        case 'or': result=r(1)|r(2); writeReg(a[0],result); break;
        case 'xor': result=r(1)^r(2); writeReg(a[0],result); break;
        case 'sll': result=r(1)<<(r(2)&31); writeReg(a[0],result); break;
        case 'srl': result=r(1)>>>(r(2)&31); writeReg(a[0],result); break;
        case 'sra': result=r(1)>>(r(2)&31); writeReg(a[0],result); break;
        case 'slt': result=r(1)<r(2)?1:0; writeReg(a[0],result); break;
        case 'sltu': result=(r(1)>>>0)<(r(2)>>>0)?1:0; writeReg(a[0],result); break;
        case 'addi': result=r(1)+imm(2); writeReg(a[0],result); break;
        case 'andi': result=r(1)&imm(2); writeReg(a[0],result); break;
        case 'ori': result=r(1)|imm(2); writeReg(a[0],result); break;
        case 'xori': result=r(1)^imm(2); writeReg(a[0],result); break;
        case 'slti': result=r(1)<imm(2)?1:0; writeReg(a[0],result); break;
        case 'sltiu': result=(r(1)>>>0)<(imm(2)>>>0)?1:0; writeReg(a[0],result); break;
        case 'slli': result=r(1)<<(imm(2)&31); writeReg(a[0],result); break;
        case 'srli': result=r(1)>>>(imm(2)&31); writeReg(a[0],result); break;
        case 'srai': result=r(1)>>(imm(2)&31); writeReg(a[0],result); break;
        case 'li': result=imm(1); writeReg(a[0],result); break;
        case 'mv': result=r(1); writeReg(a[0],result); break;
        case 'nop': break;
        case 'lw': { const m=memOperand(a[1]), addr=(regs[m.base]+m.offset)|0; result=memory.get(addr>>>0)||0; writeReg(a[0],result); message=`${ins.text}  ; ${hex(addr)} → ${signed(result)}`; break; }
        case 'sw': { const m=memOperand(a[1]), addr=(regs[m.base]+m.offset)|0; result=r(0); memory.set(addr>>>0,signed(result)); lastReg=-1; message=`${ins.text}  ; ${signed(result)} → ${hex(addr)}`; break; }
        case 'beq': if(r(0)===r(1)) next=targetIndex(a[2]); break;
        case 'bne': if(r(0)!==r(1)) next=targetIndex(a[2]); break;
        case 'blt': if(r(0)<r(1)) next=targetIndex(a[2]); break;
        case 'bge': if(r(0)>=r(1)) next=targetIndex(a[2]); break;
        case 'bltu': if((r(0)>>>0)<(r(1)>>>0)) next=targetIndex(a[2]); break;
        case 'bgeu': if((r(0)>>>0)>=(r(1)>>>0)) next=targetIndex(a[2]); break;
        case 'j': next=targetIndex(a[0]); break;
        case 'jal': { const rd=a.length===1?'ra':a[0], label=a.length===1?a[0]:a[1]; writeReg(rd,beforePc+4); next=targetIndex(label); result=beforePc+4; break; }
        case 'jalr': { const dest=(r(1)+imm(2))&~1; writeReg(a[0],beforePc+4); next=targetIndex(String(dest)); result=beforePc+4; break; }
        case 'lui': result=imm(1)<<12; writeReg(a[0],result); break;
        case 'auipc': result=beforePc+(imm(1)<<12); writeReg(a[0],result); break;
        case 'ecall': { const service=regs[17]; if(service===1){consoleLines.push(String(regs[10])); message=`ecall · print integer ${regs[10]}`;} else if(service===10||service===93){message='ecall · exit'; next=program.length;} else {message=`ecall · service ${service} (not implemented)`;} break; }
        default: throw new Error(`Instruction ${op} is not implemented`);
      }
      if (result !== null) alu={op:ins.op,result:signed(result),zero:signed(result)===0,negative:signed(result)<0};
      pcIndex=next; cycle++; retired++;
      logEntries.push({cycle,text:`${hex(beforePc)}  ${message}`,kind:'ok'});
      if(logEntries.length>300) logEntries.shift();
      history.push(stateSnapshot()); historyCursor=history.length-1;
      lastErrorLine=-1;
      if (pcIndex < 0 || pcIndex >= program.length) finishProgram(); else { $('statusBanner').className='status-banner running'; $('statusText').textContent=`Executing · ${program[pcIndex].text}`; $('statusDetail').textContent='PROCESSING'; }
      renderAll();
      return true;
    } catch(e) {
      pauseRun(); $('statusBanner').className='status-banner error'; $('statusText').textContent=`Runtime error · line ${ins.line+1}: ${e.message}`; $('statusDetail').textContent='EXECUTION HALTED';
      logEntries.push({cycle,text:`Runtime error at line ${ins.line+1}: ${e.message}`,kind:'error'}); renderAll(); return false;
    }
  }
  function finishProgram() { pauseRun(); $('statusBanner').className='status-banner'; $('statusText').textContent=`Program finished. ${retired} instruction${retired===1?'':'s'} retired in ${cycle} cycle${cycle===1?'':'s'}.`; $('statusDetail').textContent='PROGRAM EXITED'; }
  function pauseRun() { if(runTimer){clearInterval(runTimer);runTimer=null;} if($('runBtn')) { $('runBtn').innerHTML='<span class="play-icon">▶</span> Run'; $('runBtn').classList.remove('is-paused'); } }
  function toggleRun() {
    if(runTimer){pauseRun();$('statusBanner').className='status-banner';$('statusText').textContent='Execution paused.';$('statusDetail').textContent='PAUSED';return;}
    if(!program.length){if(!assemble())return;}
    if(pcIndex<0||pcIndex>=program.length){$('statusText').textContent='Program has ended. Press Reset to run it again.';return;}
    $('runBtn').innerHTML='Ⅱ Pause'; $('statusBanner').className='status-banner running'; $('statusText').textContent='Execution running…'; $('statusDetail').textContent='RUNNING';
    executeOne();
    if(pcIndex>=0&&pcIndex<program.length) runTimer=setInterval(()=>{if(!executeOne())pauseRun();},Number($('speedSelect').value));
  }
  function goBack() { pauseRun(); if(historyCursor>0){historyCursor--;restore(history[historyCursor]);$('statusBanner').className='status-banner';$('statusText').textContent='Stepped back · machine state restored.';$('statusDetail').textContent='REWOUND';renderAll();}else toast('Already at the beginning'); }
  function exitProgram() { pauseRun(); $('statusBanner').className='status-banner'; $('statusText').textContent='Program exited by user. Simulator state is preserved; Reset to start again.'; $('statusDetail').textContent='EXITED BY USER'; $('runBtn').disabled=true; setTimeout(()=>$('runBtn').disabled=false,300); }

  function updateGutter() {
    const count=Math.max(1,editor.value.split('\n').length); let html='';
    for(let i=0;i<count;i++){const cls=i===lastErrorLine?'error-line':(program[pcIndex]&&program[pcIndex].line===i?'active-line':'');html+=`<span class="${cls}">${i+1}</span>\n`;}
    gutter.innerHTML=html; $('lineCount').textContent=editor.value.split('\n').length;
  }
  function setStatus(text, detail='READY'){$('statusBanner').className='status-banner';$('statusText').textContent=text;$('statusDetail').textContent=detail;}
  function registerHTML() {
    let body=''; for(let i=0;i<32;i++){const val=regs[i];body+=`<tr class="${i===lastReg?'changed ':''}${i===0?'zero-reg':''}"><td>x${i}</td><td>${REG_NAMES[i]}</td><td>${hex(val)}</td><td>${signed(val)}</td></tr>`;}
    return `<table class="reg-table"><thead><tr><th>Reg</th><th>ABI</th><th>Hex</th><th>Signed</th></tr></thead><tbody>${body}</tbody></table>`;
  }
  function renderInspector() {
    const box=$('inspectorContent'), note=$('inspectorNote');
    if(currentInspector==='registers'){note.textContent='x0 stays 0. sp starts at the top of memory.';box.innerHTML=registerHTML();}
    else if(currentInspector==='encoding'){
      note.textContent='Instruction preview · compact teaching word, not a bit-accurate machine-code encoder.';
      if(!program.length){box.innerHTML='<div class="empty-state"><strong>No assembled instructions</strong><span>Assemble source to inspect its instruction preview.</span></div>';return;}
      box.innerHTML=`<table class="data-table"><thead><tr><th>Address</th><th>Opcode</th><th>Class</th><th>Preview word</th></tr></thead><tbody>${program.map((p,i)=>`<tr><td>${hex(START_PC+i*4)}</td><td>${escapeHTML(p.op)}</td><td>${p.encoding.opClass}</td><td>${hex(p.encoding.word)}</td></tr>`).join('')}</tbody></table>`;
    } else {note.textContent='Single-cycle teaching datapath · RV32I subset';box.innerHTML=`<div class="control-list"><div class="diag-row"><b>Datapath</b> · single-cycle, 32-bit</div><div class="diag-row"><b>Next PC</b> · ${hex(START_PC+pcIndex*4)}</div><div class="diag-row"><b>Instruction</b> · ${escapeHTML(program[pcIndex]?.text||'—')}</div><div class="diag-row"><b>Branch / jump</b> · ${program[pcIndex]&&['beq','bne','blt','bge','bltu','bgeu','jal','jalr','j'].includes(program[pcIndex].op)?'Control transfer':'Sequential PC + 4'}</div><div class="diag-row"><b>Memory interface</b> · word values at byte addresses</div></div>`;}
  }
  function renderListing(){
    if(!program.length)return '<div class="empty-state"><strong>Nothing assembled yet</strong><span>Your instructions will appear here after assembly.</span></div>';
    const rows=program.map((p,i)=>`<tr class="${i===pcIndex?'current':''}"><td>${i===pcIndex?'':' '}</td><td>${hex(START_PC+i*4)}</td><td>${hex(p.encoding.word)}</td><td>${escapeHTML(p.text)}</td><td>${p.line+1}: ${escapeHTML(editor.value.split(/\r?\n/)[p.line]?.trim()||p.text)}</td></tr>`).join('');
    return `<table class="listing-table"><thead><tr><th>BP</th><th>Address</th><th>Machine preview</th><th>Disassembly</th><th>Source</th></tr></thead><tbody>${rows}</tbody></table>`;
  }
  function renderMemory(){
    const entries=[...memory.entries()].sort((a,b)=>a[0]-b[0]);
    if(!entries.length)return '<div class="empty-state"><strong>Memory is empty</strong><span>Use sw to store a word. Values are shown by byte address.</span></div>';
    return `<table class="data-table"><thead><tr><th>Address</th><th>Hex</th><th>Signed</th><th>Unsigned</th></tr></thead><tbody>${entries.map(([addr,val])=>`<tr><td>${hex(addr)}</td><td>${hex(val)}</td><td>${signed(val)}</td><td>${val>>>0}</td></tr>`).join('')}</tbody></table>`;
  }
  function renderLog(){return logEntries.length?logEntries.slice().reverse().map(x=>`<div class="log-row"><span class="log-cycle">C${x.cycle}</span><span class="log-${x.kind}">${escapeHTML(x.text)}</span></div>`).join(''):'<div class="empty-state"><strong>No execution history yet</strong><span>Assemble and step through a program to see events here.</span></div>';}
  function renderConsole(){return consoleLines.length?consoleLines.map((x,i)=>`<div class="console-line"><span style="color:#96a2b5">[${i+1}]</span> ${escapeHTML(x)}</div>`).join(''):'<div class="empty-state"><strong>Console output will appear here</strong><span>Use ecall with a7 = 1 to print a0 as an integer.</span></div>';}
  function renderMetrics(){return `<div class="metric-grid"><div class="metric-card"><span>Cycles</span><b>${cycle}</b><small>single-cycle model</small></div><div class="metric-card"><span>Instructions retired</span><b>${retired}</b><small>executed instructions</small></div><div class="metric-card"><span>CPI</span><b>${retired?(cycle/retired).toFixed(2):'—'}</b><small>cycles per instruction</small></div><div class="metric-card"><span>Program size</span><b>${program.length}</b><small>assembled instructions</small></div></div>`;}
  function renderDiagnostics(){return `<div class="diag-row"><b>${program.length?'Program assembled':'Ready'}</b> · ${program.length?`${program.length} instruction${program.length===1?'':'s'} parsed with no active assembler errors.`:'No program assembled. Source edits stay in this browser.'}</div><div class="diag-row"><b>Simulation model</b> · RV32I teaching subset; 32 integer registers, byte-addressed word memory, one instruction per cycle.</div><div class="diag-row"><b>Encoding note</b> · Preview words are mnemonic-class teaching fingerprints, not exact binary encodings. This simulator does not model pipelining, interrupts, privilege modes, or real hardware timing.</div>`;}
  function renderBottom(){const target=$('bottomContent');if(currentBottom==='listing')target.innerHTML=renderListing();else if(currentBottom==='memory')target.innerHTML=renderMemory();else if(currentBottom==='log')target.innerHTML=renderLog();else if(currentBottom==='console')target.innerHTML=renderConsole();else if(currentBottom==='metrics')target.innerHTML=renderMetrics();else target.innerHTML=renderDiagnostics();$('logCount').textContent=logEntries.length;$('listingCount').textContent=program.length;}
  function renderAll(){updateGutter();renderInspector();renderBottom();$('pcReadout').textContent=hex(START_PC+pcIndex*4);$('cycleReadout').textContent=cycle;$('retiredReadout').textContent=retired;$('backBtn').disabled=historyCursor<=0;$('aluReadout').innerHTML=alu?`${escapeHTML(alu.op)} <b>→</b> ${hex(alu.result)} (${signed(alu.result)}) <b>·</b> zero <span>${alu.zero?1:0}</span> <b>·</b> negative <span>${alu.negative?1:0}</span>`:'Waiting for instruction <b>·</b> zero <span>0</span> <b>·</b> negative <span>0</span>';}
  function switchBottom(view){currentBottom=view;document.querySelectorAll('.bottom-tab[data-view]').forEach(x=>x.classList.toggle('active',x.dataset.view===view));renderBottom();}
  function switchInspector(view){currentInspector=view;document.querySelectorAll('.inspector-tab').forEach(x=>x.classList.toggle('active',x.dataset.view===view));renderInspector();}
  function toast(text){const el=$('toast');el.textContent=text;el.classList.add('show');clearTimeout(toastTimer);toastTimer=setTimeout(()=>el.classList.remove('show'),2200);}
  function loadSample(name){if(!samples[name])return;pauseRun();editor.value=samples[name];$('programName').value=name==='arithmetic'?'arithmetic-demo':name==='memory'?'memory-demo':'loop-demo';lastErrorLine=-1;program=[];setStatus('Sample loaded. Press Assemble to translate source into instructions.','SOURCE EDITED');$('editorState').textContent='Source ready';clearMachine();history=[];renderAll();toast('Loaded '+name+' sample');}
  function saveLocal(){const name=$('programName').value.trim()||'my-program';try{const all=JSON.parse(localStorage.getItem('coasim-programs')||'{}');all[name]=editor.value;localStorage.setItem('coasim-programs',JSON.stringify(all));updateSaved();$('savedSelect').value=name;toast(`Saved “${name}” in this browser`);}catch(e){toast('Could not save locally: browser storage unavailable');}}
  function updateSaved(){const el=$('savedSelect'),prev=el.value;let names=[];try{names=Object.keys(JSON.parse(localStorage.getItem('coasim-programs')||'{}'));}catch{}el.innerHTML='<option value="">Load saved…</option>'+names.map(n=>`<option value="${escapeHTML(n)}">${escapeHTML(n)}</option>`).join('');if(names.includes(prev))el.value=prev;}
  function loadSaved(name){if(!name)return;try{const all=JSON.parse(localStorage.getItem('coasim-programs')||'{}');if(name in all){editor.value=all[name];$('programName').value=name;program=[];clearMachine();history=[];setStatus(`Loaded “${name}”. Assemble to run the source.`,'SOURCE LOADED');renderAll();}}catch{toast('Could not read saved programs');}}
  function exportSource(){const blob=new Blob([editor.value],{type:'text/plain;charset=utf-8'}),a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download=($('programName').value.trim()||'program')+'.s';a.click();URL.revokeObjectURL(a.href);toast('Assembly source exported');}
  function importSource(file){if(!file)return;const reader=new FileReader();reader.onload=()=>{editor.value=String(reader.result||'');$('programName').value=file.name.replace(/\.(s|asm|txt)$/i,'');program=[];clearMachine();history=[];setStatus(`Imported ${file.name}. Assemble to run the source.`,'SOURCE IMPORTED');renderAll();};reader.onerror=()=>toast('Unable to read that file');reader.readAsText(file);}

  editor.value=samples.arithmetic;
  updateSaved();
  editor.addEventListener('input',()=>{lastErrorLine=-1;updateGutter();$('editorState').textContent='Unsaved source changes';if(program.length){program=[];clearMachine();history=[];setStatus('Source changed. Assemble again to update the program.','SOURCE EDITED');renderAll();}});
  editor.addEventListener('scroll',()=>{gutter.scrollTop=editor.scrollTop;});
  editor.addEventListener('keydown',e=>{if((e.ctrlKey||e.metaKey)&&e.key==='Enter'){e.preventDefault();assemble();}if(e.key==='Tab'){e.preventDefault();const s=editor.selectionStart,en=editor.selectionEnd;editor.setRangeText('    ',s,en,'end');editor.dispatchEvent(new Event('input'));}});
  $('assembleBtn').addEventListener('click',assemble);$('runBtn').addEventListener('click',toggleRun);$('stepBtn').addEventListener('click',()=>{pauseRun();if(!program.length&&!assemble())return;executeOne();});$('backBtn').addEventListener('click',goBack);$('stopBtn').addEventListener('click',()=>{pauseRun();setStatus('Execution stopped. Reset to restore the initial machine state.','STOPPED');});$('resetBtn').addEventListener('click',()=>{if(!program.length){if(assemble())toast('Machine reset');return;}resetMachine();});$('exitBtn').addEventListener('click',exitProgram);
  $('sampleSelect').addEventListener('change',e=>{if(e.target.value!=='starter')loadSample(e.target.value);e.target.value='starter';});$('themeBtn').addEventListener('click',()=>{document.body.classList.toggle('dark');$('themeBtn').innerHTML=document.body.classList.contains('dark')?'☀ Light theme':'<span class="sun-icon">◐</span> Dark theme';});$('fullscreenBtn').addEventListener('click',()=>{if(!document.fullscreenElement)document.documentElement.requestFullscreen?.().catch(()=>toast('Full screen is not available'));else document.exitFullscreen?.();});$('exportBtn').addEventListener('click',exportSource);$('importFile').addEventListener('change',e=>{importSource(e.target.files[0]);e.target.value='';});$('saveBtn').addEventListener('click',saveLocal);$('savedSelect').addEventListener('change',e=>loadSaved(e.target.value));$('clearBtn').addEventListener('click',()=>{editor.value='';program=[];clearMachine();history=[];lastErrorLine=-1;setStatus('Editor cleared. Add assembly source to begin.','NO SOURCE');updateGutter();renderAll();editor.focus();});$('limitsBtn').addEventListener('click',()=>$('limitsDialog').showModal());$('closeDialog').addEventListener('click',()=>$('limitsDialog').close());$('limitsDialog').addEventListener('click',e=>{if(e.target===$('limitsDialog'))$('limitsDialog').close();});$('collapseBtn').addEventListener('click',()=>document.body.classList.toggle('bottom-collapsed'));
  document.querySelectorAll('.bottom-tab[data-view]').forEach(b=>b.addEventListener('click',()=>switchBottom(b.dataset.view)));document.querySelectorAll('.inspector-tab').forEach(b=>b.addEventListener('click',()=>switchInspector(b.dataset.view)));
  document.addEventListener('keydown',e=>{if((e.ctrlKey||e.metaKey)&&e.key==='Enter'){e.preventDefault();assemble();}if(e.key==='F10'){e.preventDefault();$('stepBtn').click();}if(e.key==='Escape'&&$('limitsDialog').open)$('limitsDialog').close();});
  $('menuBtn').addEventListener('click',()=>document.querySelector('.primary-tools').classList.toggle('menu-open'));
  updateSaved();renderAll();
})();
