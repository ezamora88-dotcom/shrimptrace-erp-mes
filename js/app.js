(function() {
  'use strict';

  // =========================================================================
  // 1. PURE-JS ISO/IEC 18004 QR CODE GENERATOR (VERSIONS 1-10, ECC LEVEL L)
  // =========================================================================
  const QRGen = (() => {
    const GF_EXP = new Uint8Array(512);
    const GF_LOG = new Uint8Array(256);
    {
      let x = 1;
      for (let i = 0; i < 255; i++) {
        GF_EXP[i] = x;
        GF_LOG[x] = i;
        x <<= 1;
        if (x & 0x100) x ^= 0x11d;
      }
      for (let i = 255; i < 512; i++) GF_EXP[i] = GF_EXP[i - 255];
    }
    function gfMul(a, b) {
      if (a === 0 || b === 0) return 0;
      return GF_EXP[GF_LOG[a] + GF_LOG[b]];
    }
    function rsPoly(ecCount) {
      let poly = [1];
      for (let i = 0; i < ecCount; i++) {
        const next = new Array(poly.length + 1).fill(0);
        const factor = GF_EXP[i];
        for (let j = 0; j < poly.length; j++) {
          next[j] ^= poly[j];
          next[j + 1] ^= gfMul(poly[j], factor);
        }
        poly = next;
      }
      return poly;
    }
    function rsEncode(data, ecCount) {
      const gen = rsPoly(ecCount);
      const rem = new Uint8Array(ecCount);
      for (let i = 0; i < data.length; i++) {
        const factor = data[i] ^ rem[0];
        for (let j = 0; j < ecCount - 1; j++) rem[j] = rem[j + 1];
        rem[ecCount - 1] = 0;
        if (factor !== 0) {
          for (let j = 0; j < ecCount; j++) rem[j] ^= gfMul(gen[j + 1], factor);
        }
      }
      return Array.from(rem);
    }

    const SPECS = {
      1:  { cap: 19,  blocks: [[1, 19, 7]], align: [] },
      2:  { cap: 34,  blocks: [[1, 34, 10]], align: [6, 18] },
      3:  { cap: 55,  blocks: [[1, 55, 15]], align: [6, 22] },
      4:  { cap: 80,  blocks: [[1, 80, 20]], align: [6, 26] },
      5:  { cap: 108, blocks: [[1, 108, 26]], align: [6, 30] },
      6:  { cap: 136, blocks: [[2, 68, 18]], align: [6, 34] },
      7:  { cap: 156, blocks: [[2, 78, 20]], align: [6, 22, 38] },
      8:  { cap: 194, blocks: [[2, 97, 24]], align: [6, 24, 42] },
      9:  { cap: 232, blocks: [[2, 116, 30]], align: [6, 26, 46] },
      10: { cap: 274, blocks: [[2, 68, 18], [2, 69, 18]], align: [6, 28, 50] }
    };
    const FORMAT_BITS_L = [0x77C4, 0x72F3, 0x7DAA, 0x789D, 0x662F, 0x6318, 0x6C41, 0x6976];
    const VERSION_BITS = { 7: 0x07C94, 8: 0x085BC, 9: 0x09A99, 10: 0x0A4D3 };

    function chooseVersion(byteLen) {
      for (let v = 1; v <= 10; v++) {
        const countBits = v <= 9 ? 8 : 16;
        const maxBytes = Math.floor((SPECS[v].cap * 8 - 4 - countBits) / 8);
        if (byteLen <= maxBytes) return v;
      }
      return 10;
    }

    function encodeCodewords(bytes, version) {
      const spec = SPECS[version];
      const bits = [];
      const pushBits = (val, len) => {
        for (let i = len - 1; i >= 0; i--) bits.push((val >>> i) & 1);
      };
      pushBits(0b0100, 4);
      pushBits(bytes.length, version <= 9 ? 8 : 16);
      for (const b of bytes) pushBits(b, 8);
      const totalDataBits = spec.cap * 8;
      const terminator = Math.min(4, totalDataBits - bits.length);
      for (let i = 0; i < terminator; i++) bits.push(0);
      while (bits.length % 8 !== 0) bits.push(0);
      const padBytes = [0xEC, 0x11];
      let padIdx = 0;
      while (bits.length < totalDataBits) {
        pushBits(padBytes[padIdx % 2], 8);
        padIdx++;
      }
      const dataBytes = [];
      for (let i = 0; i < bits.length; i += 8) {
        let v = 0;
        for (let j = 0; j < 8; j++) v = (v << 1) | bits[i + j];
        dataBytes.push(v);
      }
      const dataBlocks = [];
      const ecBlocks = [];
      let offset = 0;
      for (const [count, dc, ec] of spec.blocks) {
        for (let i = 0; i < count; i++) {
          const slice = dataBytes.slice(offset, offset + dc);
          offset += dc;
          dataBlocks.push(slice);
          ecBlocks.push(rsEncode(slice, ec));
        }
      }
      const out = [];
      const maxDc = Math.max(...dataBlocks.map(b => b.length));
      for (let i = 0; i < maxDc; i++) for (const b of dataBlocks) if (i < b.length) out.push(b[i]);
      const maxEc = Math.max(...ecBlocks.map(b => b.length));
      for (let i = 0; i < maxEc; i++) for (const b of ecBlocks) if (i < b.length) out.push(b[i]);
      return out;
    }

    function createMatrix(text) {
      const bytes = Array.from(new TextEncoder().encode(text)).slice(0, 268);
      const version = chooseVersion(bytes.length);
      const size = version * 4 + 17;
      const spec = SPECS[version];
      const codewords = encodeCodewords(bytes, version);

      const mod = Array.from({ length: size }, () => new Int8Array(size));
      const isFn = Array.from({ length: size }, () => new Uint8Array(size));

      const setFn = (r, c, dark) => {
        if (r >= 0 && r < size && c >= 0 && c < size) {
          mod[r][c] = dark ? 1 : -1;
          isFn[r][c] = 1;
        }
      };

      const drawFinder = (r0, c0) => {
        for (let dr = -1; dr <= 7; dr++) {
          for (let dc = -1; dc <= 7; dc++) {
            const r = r0 + dr, c = c0 + dc;
            if (r < 0 || r >= size || c < 0 || c >= size) continue;
            const inBox = dr >= 0 && dr <= 6 && dc >= 0 && dc <= 6;
            const dark = inBox && (
              dr === 0 || dr === 6 || dc === 0 || dc === 6 ||
              (dr >= 2 && dr <= 4 && dc >= 2 && dc <= 4)
            );
            setFn(r, c, dark);
          }
        }
      };
      drawFinder(0, 0);
      drawFinder(0, size - 7);
      drawFinder(size - 7, 0);

      const align = spec.align;
      for (let i = 0; i < align.length; i++) {
        for (let j = 0; j < align.length; j++) {
          const r0 = align[i], c0 = align[j];
          if (isFn[r0][c0]) continue;
          for (let dr = -2; dr <= 2; dr++) {
            for (let dc = -2; dc <= 2; dc++) {
              setFn(r0 + dr, c0 + dc, Math.max(Math.abs(dr), Math.abs(dc)) !== 1);
            }
          }
        }
      }

      for (let i = 8; i < size - 8; i++) {
        if (!isFn[6][i]) setFn(6, i, i % 2 === 0);
        if (!isFn[i][6]) setFn(i, 6, i % 2 === 0);
      }

      for (let i = 0; i <= 8; i++) {
        if (!isFn[8][i]) isFn[8][i] = 1;
        if (!isFn[i][8]) isFn[i][8] = 1;
      }
      for (let i = size - 8; i < size; i++) {
        isFn[8][i] = 1;
        isFn[i][8] = 1;
      }
      setFn(size - 8, 8, true);

      if (version >= 7) {
        const vbits = VERSION_BITS[version];
        for (let i = 0; i < 18; i++) {
          const bit = ((vbits >>> i) & 1) === 1;
          const a = Math.floor(i / 3), b = size - 11 + (i % 3);
          setFn(a, b, bit);
          setFn(b, a, bit);
        }
      }

      let bitIdx = 0;
      const totalBits = codewords.length * 8;
      let upward = true;
      for (let col = size - 1; col >= 1; col -= 2) {
        if (col === 6) col--;
        for (let step = 0; step < size; step++) {
          const r = upward ? size - 1 - step : step;
          for (let dx = 0; dx < 2; dx++) {
            const c = col - dx;
            if (isFn[r][c]) continue;
            let bit = false;
            if (bitIdx < totalBits) {
              bit = ((codewords[bitIdx >>> 3] >>> (7 - (bitIdx & 7))) & 1) === 1;
              bitIdx++;
            }
            mod[r][c] = bit ? 1 : -1;
          }
        }
        upward = !upward;
      }

      const maskFn = [
        (r, c) => (r + c) % 2 === 0,
        (r, c) => r % 2 === 0,
        (r, c) => c % 3 === 0,
        (r, c) => (r + c) % 3 === 0,
        (r, c) => (Math.floor(r / 2) + Math.floor(c / 3)) % 2 === 0,
        (r, c) => ((r * c) % 2 + (r * c) % 3) === 0,
        (r, c) => (((r * c) % 2 + (r * c) % 3) % 2) === 0,
        (r, c) => (((r + c) % 2 + (r * c) % 3) % 2) === 0
      ];

      let bestMask = 0, bestPenalty = Infinity, bestGrid = null;
      for (let m = 0; m < 8; m++) {
        const grid = mod.map(row => Int8Array.from(row));
        for (let r = 0; r < size; r++) {
          for (let c = 0; c < size; c++) {
            if (!isFn[r][c] && maskFn[m](r, c)) grid[r][c] = -grid[r][c];
          }
        }
        const fbits = FORMAT_BITS_L[m];
        for (let i = 0; i <= 5; i++) grid[8][i] = ((fbits >>> (14 - i)) & 1) ? 1 : -1;
        grid[8][7] = ((fbits >>> 8) & 1) ? 1 : -1;
        grid[8][8] = ((fbits >>> 7) & 1) ? 1 : -1;
        grid[7][8] = ((fbits >>> 6) & 1) ? 1 : -1;
        for (let i = 0; i <= 5; i++) grid[5 - i][8] = ((fbits >>> (5 - i)) & 1) ? 1 : -1;
        for (let i = 0; i < 8; i++) grid[8][size - 1 - i] = ((fbits >>> i) & 1) ? 1 : -1;
        for (let i = 0; i < 7; i++) grid[size - 1 - i][8] = ((fbits >>> (14 - i)) & 1) ? 1 : -1;

        let dark = 0, pen = 0;
        for (let r = 0; r < size; r++) {
          let run = 1;
          for (let c = 0; c < size; c++) {
            if (grid[r][c] === 1) dark++;
            if (c > 0) {
              if (grid[r][c] === grid[r][c - 1]) { run++; if (run === 5) pen += 3; else if (run > 5) pen++; }
              else run = 1;
            }
          }
        }
        pen += Math.floor(Math.abs((dark * 100) / (size * size) - 50) / 5) * 10;
        if (pen < bestPenalty) { bestPenalty = pen; bestMask = m; bestGrid = grid; }
      }
      return { size, grid: bestGrid, version, mask: bestMask };
    }

    function toSVG(text, px = 148) {
      const { size, grid } = createMatrix(text);
      const quiet = 3;
      const dim = size + quiet * 2;
      let paths = '';
      for (let r = 0; r < size; r++) {
        for (let c = 0; c < size; c++) {
          if (grid[r][c] === 1) paths += `M${c + quiet},${r + quiet}h1v1h-1z`;
        }
      }
      return `<svg xmlns="http://www.w3.org/2000/svg" width="${px}" height="${px}" viewBox="0 0 ${dim} ${dim}" shape-rendering="crispEdges" role="img" aria-label="Código QR ${esc(text)}"><rect width="${dim}" height="${dim}" fill="#ffffff" rx="2"/><path d="${paths}" fill="#0f172a"/></svg>`;
    }

    return { createMatrix, toSVG };
  })();

  // =========================================================================
  // 2. UTILITIES, HASHING & ICON LIBRARY
  // =========================================================================
  function esc(v) {
    return String(v == null ? '' : v)
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;')
      .replace(/'/g, '&#39;');
  }

  function fmtLbs(n) {
    const val = Number(n) || 0;
    return val.toLocaleString('es-EC', { minimumFractionDigits: 0, maximumFractionDigits: 1 });
  }

  function fmtInt(n) {
    return Math.round(Number(n) || 0).toLocaleString('es-EC');
  }

  function fmtUsd(n) {
    const val = Number(n) || 0;
    return '$' + val.toLocaleString('es-EC', { minimumFractionDigits: 2, maximumFractionDigits: 2 });
  }

  function fmtPct(n) {
    const val = Number(n) || 0;
    return val.toFixed(1) + '%';
  }

  function fmtDate(iso) {
    if (!iso) return '—';
    const d = new Date(iso);
    if (Number.isNaN(d.getTime())) return iso;
    return d.toLocaleDateString('es-EC', { year: 'numeric', month: '2-digit', day: '2-digit' });
  }

  function fmtDateTime(iso) {
    if (!iso) return '—';
    const d = new Date(iso);
    if (Number.isNaN(d.getTime())) return iso;
    return d.toLocaleString('es-EC', {
      year: 'numeric', month: '2-digit', day: '2-digit',
      hour: '2-digit', minute: '2-digit', hour12: false
    });
  }

  function todayISO() {
    return new Date().toISOString().slice(0, 10);
  }

  function nowLocalDatetimeInput() {
    const d = new Date();
    const pad = n => String(n).padStart(2, '0');
    return `${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())}T${pad(d.getHours())}:${pad(d.getMinutes())}`;
  }

  function computeHash(str) {
    let h1 = 0xdeadbeef ^ str.length;
    let h2 = 0x41c6ce57 ^ str.length;
    for (let i = 0; i < str.length; i++) {
      const ch = str.charCodeAt(i);
      h1 = Math.imul(h1 ^ ch, 2654435761);
      h2 = Math.imul(h2 ^ ch, 1597334677);
    }
    h1 = Math.imul(h1 ^ (h1 >>> 16), 2246822507) ^ Math.imul(h2 ^ (h2 >>> 13), 3266489909);
    h2 = Math.imul(h2 ^ (h2 >>> 16), 2246822507) ^ Math.imul(h1 ^ (h1 >>> 13), 3266489909);
    return ((h2 >>> 0).toString(16).padStart(8, '0') + (h1 >>> 0).toString(16).padStart(8, '0')).slice(0, 14);
  }

  function playBeep(ok = true) {
    try {
      const Ctx = window.AudioContext || window.webkitAudioContext;
      if (!Ctx) return;
      const ctx = new Ctx();
      const osc = ctx.createOscillator();
      const gain = ctx.createGain();
      osc.type = 'sine';
      osc.frequency.value = ok ? 920 : 320;
      gain.gain.value = 0.06;
      osc.connect(gain);
      gain.connect(ctx.destination);
      osc.start();
      setTimeout(() => { osc.stop(); ctx.close(); }, ok ? 95 : 220);
    } catch (_) {}
  }

  const ICONS = {
    dashboard: '<svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="3" width="7" height="9" rx="1"/><rect x="14" y="3" width="7" height="5" rx="1"/><rect x="14" y="12" width="7" height="9" rx="1"/><rect x="3" y="16" width="7" height="5" rx="1"/></svg>',
    recepcion: '<svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M10 2v7.31"/><path d="M14 9.3V1.99"/><path d="M8.5 2h7"/><path d="M14 9.3a6.5 6.5 0 1 1-4 0"/><path d="M5.52 16h12.96"/></svg>',
    proceso: '<svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M2 20a2 2 0 0 0 2 2h16a2 2 0 0 0 2-2V8l-7 5V8l-7 5V4a2 2 0 0 0-2-2H4a2 2 0 0 0-2 2Z"/><path d="M17 18h1"/><path d="M12 18h1"/><path d="M7 18h1"/></svg>',
    terminal: '<svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M3 7V5a2 2 0 0 1 2-2h2"/><path d="M17 3h2a2 2 0 0 1 2 2v2"/><path d="M21 17v2a2 2 0 0 1-2 2h-2"/><path d="M7 21H5a2 2 0 0 1-2-2v-2"/><rect x="7" y="7" width="3" height="3"/><rect x="14" y="7" width="3" height="3"/><rect x="7" y="14" width="3" height="3"/><path d="M14 14h3v3h-3z"/></svg>',
    frio: '<svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><line x1="2" x2="22" y1="12" y2="12"/><line x1="12" x2="12" y1="2" y2="22"/><path d="m20 16-4-4 4-4"/><path d="m4 8 4 4-4 4"/><path d="m16 4-4 4-4-4"/><path d="m8 20 4-4 4 4"/></svg>',
    acosux: '<svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10"/><path d="m9 12 2 2 4-4"/></svg>',
    qrSmall: '<svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><rect x="3" y="3" width="7" height="7"/><rect x="14" y="3" width="7" height="7"/><rect x="3" y="14" width="7" height="7"/><path d="M14 14h3v3h-3zM18 18h3v3h-3z"/></svg>',
    printer: '<svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><polyline points="6 9 6 2 18 2 18 9"/><path d="M6 18H4a2 2 0 0 1-2-2v-5a2 2 0 0 1 2-2h16a2 2 0 0 1 2 2v5a2 2 0 0 1-2 2h-2"/><rect x="6" y="14" width="12" height="8"/></svg>'
  };

  const STAGE_LABELS = {
    RECEPCION: 'Recepción',
    LABORATORIO: 'Laboratorio',
    BINES: 'Bines Aprobados',
    PROCESO: 'Línea de Proceso',
    REPROCESO: 'Reproceso',
    CONGELACION: 'Congelación',
    CAMARA_FRIO: 'Cámara de Frío',
    CONTENEDOR: 'Contenedor Reefer',
    DESPACHADO: 'Despachado'
  };

  const STAGE_COLORS = {
    RECEPCION: 'var(--chart-1)',
    LABORATORIO: 'var(--chart-2)',
    BINES: 'var(--primary)',
    PROCESO: 'var(--chart-3)',
    REPROCESO: 'var(--warning)',
    CONGELACION: 'var(--chart-4)',
    CAMARA_FRIO: 'var(--chart-5)',
    CONTENEDOR: 'var(--success)',
    DESPACHADO: 'var(--success)'
  };

  const LINEAS_PROCESO = ['Entero', 'Descabezado', 'Cola', 'IQF', 'Bloque'];
  const TALLAS_CAMARON = ['10/20', '20/30', '30/40', '41/50', '51/60', '61/70'];

  const PLANT_STATIONS = [
    { id: 'EST_1',  code: 'Estación 1',  short: 'Ingreso a Proceso',           label: 'Estación 1: Ingreso a Proceso (Descabezado / Clasificación)', etapa: 'PROCESO',     defaultTemp: 3.0,   badge: 'badge-info' },
    { id: 'EST_2A', code: 'Estación 2A', short: 'Congelación - Túneles',       label: 'Estación 2A: Congelación - Túneles',                         etapa: 'CONGELACION', defaultTemp: -29.0, badge: 'badge-info' },
    { id: 'EST_2B', code: 'Estación 2B', short: 'Congelación - Salmuera',      label: 'Estación 2B: Congelación - Máquina de Salmuera',             etapa: 'CONGELACION', defaultTemp: -15.0, badge: 'badge-warning' },
    { id: 'EST_3',  code: 'Estación 3',  short: 'Ingreso a Cámara de Frío',    label: 'Estación 3: Ingreso a Cámara de Frío (Ubicación Física)',    etapa: 'CAMARA_FRIO', defaultTemp: -19.5, badge: 'badge-primary' },
    { id: 'EST_4',  code: 'Estación 4',  short: 'Salida / Embarque Contenedor',label: 'Estación 4: Salida de Cámara / Embarque a Contenedor',       etapa: 'CONTENEDOR',  defaultTemp: -20.0, badge: 'badge-success' }
  ];

  function fmtDuration(ms) {
    if (!ms || ms < 0) return '0m';
    const totalMins = Math.floor(ms / 60000);
    const days = Math.floor(totalMins / 1440);
    const hours = Math.floor((totalMins % 1440) / 60);
    const mins = totalMins % 60;
    if (days > 0) return `${days}d ${hours}h ${mins}m`;
    if (hours > 0) return `${hours}h ${mins}m`;
    return `${mins}m`;
  }

  // =========================================================================
  // 2B. PURE-JS ACOSUX IMPORT FILE EXPORTER (.CSV & GENUINE OPENXML .XLSX)
  // =========================================================================
  const ExportUtils = (() => {
    const CRC_TABLE = (() => {
      const t = new Uint32Array(256);
      for (let i = 0; i < 256; i++) {
        let c = i;
        for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
        t[i] = c >>> 0;
      }
      return t;
    })();

    function crc32(bytes) {
      let c = 0xffffffff;
      for (let i = 0; i < bytes.length; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
      return (c ^ 0xffffffff) >>> 0;
    }

    function buildZip(files) {
      const enc = new TextEncoder();
      const localParts = [];
      const centralParts = [];
      let offset = 0;

      for (const f of files) {
        const nameBytes = enc.encode(f.name);
        const dataBytes = enc.encode(f.content);
        const crc = crc32(dataBytes);

        const lh = new Uint8Array(30 + nameBytes.length);
        const lhv = new DataView(lh.buffer);
        lhv.setUint32(0, 0x04034b50, true);
        lhv.setUint16(4, 20, true);
        lhv.setUint16(6, 0, true);
        lhv.setUint16(8, 0, true); // store (no compression)
        lhv.setUint16(10, 0, true);
        lhv.setUint16(12, 0, true);
        lhv.setUint32(14, crc, true);
        lhv.setUint32(18, dataBytes.length, true);
        lhv.setUint32(22, dataBytes.length, true);
        lhv.setUint16(26, nameBytes.length, true);
        lhv.setUint16(28, 0, true);
        lh.set(nameBytes, 30);

        const ch = new Uint8Array(46 + nameBytes.length);
        const chv = new DataView(ch.buffer);
        chv.setUint32(0, 0x02014b50, true);
        chv.setUint16(4, 20, true);
        chv.setUint16(6, 20, true);
        chv.setUint16(8, 0, true);
        chv.setUint16(10, 0, true);
        chv.setUint16(12, 0, true);
        chv.setUint16(14, 0, true);
        chv.setUint32(16, crc, true);
        chv.setUint32(20, dataBytes.length, true);
        chv.setUint32(24, dataBytes.length, true);
        chv.setUint16(28, nameBytes.length, true);
        chv.setUint16(30, 0, true);
        chv.setUint16(32, 0, true);
        chv.setUint16(34, 0, true);
        chv.setUint16(36, 0, true);
        chv.setUint32(38, 0, true);
        chv.setUint32(42, offset, true);
        ch.set(nameBytes, 46);

        localParts.push(lh, dataBytes);
        centralParts.push(ch);
        offset += lh.length + dataBytes.length;
      }

      const centralSize = centralParts.reduce((s, b) => s + b.length, 0);
      const eocd = new Uint8Array(22);
      const ev = new DataView(eocd.buffer);
      ev.setUint32(0, 0x06054b50, true);
      ev.setUint16(4, 0, true);
      ev.setUint16(6, 0, true);
      ev.setUint16(8, files.length, true);
      ev.setUint16(10, files.length, true);
      ev.setUint32(12, centralSize, true);
      ev.setUint32(16, offset, true);
      ev.setUint16(20, 0, true);

      const total = offset + centralSize + eocd.length;
      const out = new Uint8Array(total);
      let pos = 0;
      for (const p of [...localParts, ...centralParts, eocd]) {
        out.set(p, pos);
        pos += p.length;
      }
      return out;
    }

    function colLetter(n) {
      let s = '';
      while (n >= 0) {
        s = String.fromCharCode((n % 26) + 65) + s;
        n = Math.floor(n / 26) - 1;
      }
      return s;
    }

    function xmlEsc(v) {
      return String(v == null ? '' : v)
        .replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
    }

    function buildSheetXml(rows) {
      const body = rows.map((row, rIdx) => {
        const cells = row.map((val, cIdx) => {
          const ref = `${colLetter(cIdx)}${rIdx + 1}`;
          if (typeof val === 'number' && Number.isFinite(val)) {
            return `<c r="${ref}"><v>${val}</v></c>`;
          }
          return `<c r="${ref}" t="inlineStr"><is><t>${xmlEsc(val)}</t></is></c>`;
        }).join('');
        return `<row r="${rIdx + 1}">${cells}</row>`;
      }).join('');
      return `<?xml version="1.0" encoding="UTF-8" standalone="yes"?><worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main"><sheetData>${body}</sheetData></worksheet>`;
    }

    function createXlsxBytes(sheets) {
      const files = [
        {
          name: '[Content_Types].xml',
          content: `<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types"><Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/><Default Extension="xml" ContentType="application/xml"/><Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>${sheets.map((_, i) => `<Override PartName="/xl/worksheets/sheet${i + 1}.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>`).join('')}</Types>`
        },
        {
          name: '_rels/.rels',
          content: `<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships"><Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/></Relationships>`
        },
        {
          name: 'xl/workbook.xml',
          content: `<?xml version="1.0" encoding="UTF-8" standalone="yes"?><workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"><sheets>${sheets.map((sh, i) => `<sheet name="${xmlEsc(sh.name.slice(0, 31))}" sheetId="${i + 1}" r:id="rId${i + 1}"/>`).join('')}</sheets></workbook>`
        },
        {
          name: 'xl/_rels/workbook.xml.rels',
          content: `<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">${sheets.map((_, i) => `<Relationship Id="rId${i + 1}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet${i + 1}.xml"/>`).join('')}</Relationships>`
        }
      ];
      sheets.forEach((sh, i) => {
        files.push({ name: `xl/worksheets/sheet${i + 1}.xml`, content: buildSheetXml(sh.rows) });
      });
      return buildZip(files);
    }

    function createCsvString(rows) {
      const escCell = (v) => {
        const s = String(v == null ? '' : v);
        return /[",\n;]/.test(s) ? `"${s.replace(/"/g, '""')}"` : s;
      };
      return '\uFEFF' + rows.map(r => r.map(escCell).join(',')).join('\r\n');
    }

    function triggerDownload(blob, filename) {
      const url = URL.createObjectURL(blob);
      const a = document.createElement('a');
      a.href = url;
      a.download = filename;
      a.click();
      setTimeout(() => URL.revokeObjectURL(url), 1200);
    }

    return { createXlsxBytes, createCsvString, triggerDownload };
  })();

  // =========================================================================
  // 3. DUAL PERSISTENCE ENGINE (IndexedDB + LocalStorage Mirror)
  // =========================================================================
  const StorageEngine = (() => {
    const DB_NAME = 'ShrimpTraceERP_MES_DB';
    const STORE_NAME = 'plantState';
    const RECORD_KEY = 'current_v5';
    const LS_KEY = 'shrimptrace_erp_mes_v5_state';
    let dbInstance = null;
    let mode = 'LocalStorage';

    function openIDB() {
      return new Promise((resolve) => {
        if (typeof indexedDB === 'undefined') return resolve(null);
        try {
          const req = indexedDB.open(DB_NAME, 2);
          req.onupgradeneeded = (e) => {
            const db = e.target.result;
            if (!db.objectStoreNames.contains(STORE_NAME)) {
              db.createObjectStore(STORE_NAME, { keyPath: 'key' });
            }
          };
          req.onsuccess = (e) => {
            dbInstance = e.target.result;
            mode = 'IndexedDB + LocalStorage';
            resolve(dbInstance);
          };
          req.onerror = () => resolve(null);
        } catch (_) {
          resolve(null);
        }
      });
    }

    async function load() {
      await openIDB();
      if (dbInstance) {
        const fromIDB = await new Promise((resolve) => {
          try {
            const tx = dbInstance.transaction(STORE_NAME, 'readonly');
            const req = tx.objectStore(STORE_NAME).get(RECORD_KEY);
            req.onsuccess = () => resolve(req.result ? req.result.data : null);
            req.onerror = () => resolve(null);
          } catch (_) { resolve(null); }
        });
        if (fromIDB && fromIDB.passports && Array.isArray(fromIDB.receptionLots)) return fromIDB;
      }
      try {
        const raw = localStorage.getItem(LS_KEY);
        if (raw) {
          const parsed = JSON.parse(raw);
          if (parsed && parsed.passports && Array.isArray(parsed.receptionLots)) return parsed;
        }
      } catch (_) {}
      return null;
    }

    async function save(stateObj) {
      stateObj.meta.lastUpdated = new Date().toISOString();
      try {
        localStorage.setItem(LS_KEY, JSON.stringify(stateObj));
      } catch (_) {}
      if (dbInstance) {
        await new Promise((resolve) => {
          try {
            const tx = dbInstance.transaction(STORE_NAME, 'readwrite');
            tx.objectStore(STORE_NAME).put({ key: RECORD_KEY, data: stateObj });
            tx.oncomplete = () => resolve(true);
            tx.onerror = () => resolve(false);
          } catch (_) { resolve(false); }
        });
      }
      updatePersistenceIndicator();
    }

    function updatePersistenceIndicator() {
      const el = document.getElementById('persistence-status');
      if (!el) return;
      const hhmm = new Date().toLocaleTimeString('es-EC', { hour: '2-digit', minute: '2-digit', second: '2-digit', hour12: false });
      el.innerHTML = `<span class="w-2 h-2 rounded-full shrink-0" style="background-color: var(--success);"></span><span class="truncate">${esc(mode)} · ${hhmm}</span>`;
    }

    return { load, save, updatePersistenceIndicator, getMode: () => mode };
  })();

  // =========================================================================
  // 4. FULL REALISTIC PLANT OPERATION DATASET (5 STAGED LOTS + 1 SHIPPED OP)
  // =========================================================================
  function buildInitialState() {
    const s = {
      meta: {
        empresa: 'Empacadora Pacífico Sur S.A.',
        ruc: '0992847512001',
        planta: 'Planta Industrial Guayaquil — Km 14.5 Vía a la Costa',
        codEmpresaAcosux: 'EMP-01',
        turnoActual: 'Turno A (06:00 – 14:00)',
        operadorActivo: 'Ing. Carlos Mendoza',
        version: '5.0.0',
        lastUpdated: '2026-12-13T03:00:00.000Z'
      },
      counters: { op: 202, lot: 26507, guia: 428, proceso: 4, reproceso: 1, cajeta: 6, contenedor: 1, acosux: 6, audit: 0 },
      ordenesProduccion: [
        {
          id: 'OP-2026-201',
          cliente: 'Pacific Rim Seafood Co.',
          destino: 'Qingdao, China',
          producto: 'Entero',
          tallaObjetivo: '10/20',
          productoTalla: 'Entero 10/20',
          librasMeta: 50000,
          presentacionCajetaLbs: 2,
          cajetasMeta: 25000,
          certificacionRequerida: 'ASC',
          fechaEntrega: '2026-12-22',
          estado: 'EN_PROCESO',
          creadoEn: '2026-12-10T06:30:00.000Z'
        },
        {
          id: 'OP-2026-202',
          cliente: 'Atlantic Choice Imports LLC',
          destino: 'Miami, EE.UU.',
          producto: 'IQF',
          tallaObjetivo: '41/50',
          productoTalla: 'Cola IQF 41/50',
          librasMeta: 12000,
          presentacionCajetaLbs: 4,
          cajetasMeta: 3000,
          certificacionRequerida: 'BAP 4-Star',
          fechaEntrega: '2026-12-16',
          estado: 'EMBARCADA_ACOSUX',
          contenedorDespacho: 'MSKU-849210-6',
          despachadaEn: '2026-12-12T22:15:00.000Z',
          creadoEn: '2026-12-09T07:00:00.000Z'
        }
      ],
      receptionLots: [],
      passports: {},
      acosuxQueue: [],
      auditLog: []
    };

    const addAuditSeed = (timestamp, modulo, nivel, operador, entidad, accion, mensaje) => {
      const prevHash = s.auditLog.length ? s.auditLog[s.auditLog.length - 1].hash : 'GENESIS';
      const seq = s.auditLog.length + 1;
      const hash = computeHash(`${seq}|${timestamp}|${modulo}|${entidad}|${accion}|${mensaje}|${prevHash}`);
      s.auditLog.push({ seq, timestamp, modulo, nivel, operador, entidad, accion, mensaje, prevHash, hash });
      s.counters.audit = seq;
    };

    const makeEvt = (id, timestamp, etapa, accion, ubicacion, operador, pesoEntradaLbs, pesoSalidaLbs, mermaLbs, temperaturaC, detalles) => ({
      id, timestamp, etapa, accion, ubicacion, operador, pesoEntradaLbs, pesoSalidaLbs, mermaLbs, temperaturaC, detalles,
      hash: computeHash(`${id}|${timestamp}|${etapa}|${accion}|${pesoEntradaLbs}|${pesoSalidaLbs}|${detalles}`)
    });

    const seedLotWithBins = (cfg) => {
      const lot = {
        lotId: cfg.lotId, opId: cfg.opId, granja: cfg.granja, codigoINP: cfg.codigoINP,
        piscina: cfg.piscina, sector: cfg.sector, guiaFicha: cfg.guiaFicha, placaVehiculo: cfg.placa,
        certificacion: cfg.cert, certCodigo: cfg.certCod, certVigencia: cfg.certVig,
        librasRemitidas: cfg.rem, librasRecibidas: cfg.rec, diferenciaTransporteLbs: Number((cfg.rem - cfg.rec).toFixed(2)),
        gramajeG: cfg.gram, metabisulfitoPpm: cfg.ppm, temperaturaC: cfg.temp,
        fechaLlegada: cfg.tLlegada, operadorRecepcion: cfg.opRec || 'J. Villacís', estado: 'APROBADO',
        laboratorio: {
          evaluadoEn: cfg.tLab, analista: cfg.analista || 'Q.F. Andrea Paredes',
          gramajeFinalG: cfg.gram, tallaResultante: cfg.talla, metabisulfitoFinalPpm: cfg.ppm,
          texturaFirmePct: cfg.firmeza || 96.8, mudaPct: 1.7, colorEscala: 'A2', temperaturaFinalC: cfg.temp,
          pesoPorBinLbs: cfg.binWeight, binesGeneradosIds: [], dictamen: 'APROBADO', motivoRechazo: null,
          observaciones: cfg.obs || 'Lote aprobado dentro de parámetros de exportación.'
        }
      };
      const ids = [];
      let rem = cfg.rec;
      let idx = 1;
      while (rem > 0.01) {
        const w = Number(Math.min(cfg.binWeight, rem).toFixed(2));
        rem = Number((rem - w).toFixed(2));
        const qrId = `BIN-${cfg.lotId}-${String(idx).padStart(2, '0')}`;
        const consumed = cfg.consumedAll ? w : 0;
        const disp = Number((w - consumed).toFixed(2));
        s.passports[qrId] = {
          qrId, tipo: 'BIN', lotId: lot.lotId, opId: lot.opId, etapaActual: 'BINES',
          estado: disp <= 0 ? 'AGOTADO' : 'APROBADO',
          parentLinks: [],
          origen: {
            lotId: lot.lotId, granja: lot.granja, codigoINP: lot.codigoINP,
            piscina: lot.piscina, sector: lot.sector, guiaFicha: lot.guiaFicha,
            placaVehiculo: lot.placaVehiculo, certificacion: lot.certificacion,
            certCodigo: lot.certCodigo, certVigencia: lot.certVigencia,
            librasRemitidasLote: lot.librasRemitidas, librasRecibidasLote: lot.librasRecibidas,
            fechaLlegada: lot.fechaLlegada
          },
          laboratorio: { ...lot.laboratorio, completado: true },
          pesos: { brutoLbs: w + 180, taraLbs: 180, netoInicialLbs: w, consumidoLbs: consumed, disponibleLbs: disp, mermaLbs: 0, rendimientoPct: 100 },
          detalleTecnico: { linea: 'Recepción / Pre-cámara', presentacion: cfg.pres, talla: cfg.talla, cajetaLbs: cfg.cajLbs },
          eventos: [
            makeEvt(`EVT-R-${cfg.lotId}-${idx}`, cfg.tLlegada, 'RECEPCION', `Recepción de Pesca Lote ${cfg.lotId}`, 'Andén Recepción 1', lot.operadorRecepcion, cfg.rem, cfg.rec, lot.diferenciaTransporteLbs, cfg.temp, `${cfg.granja} · Piscina ${cfg.piscina} (${cfg.sector}) · Guía ${cfg.guiaFicha} · Remitidas ${fmtLbs(cfg.rem)} lb / Recibidas ${fmtLbs(cfg.rec)} lb`),
            makeEvt(`EVT-L-${cfg.lotId}-${idx}`, cfg.tLab, 'LABORATORIO', `Aprobación Laboratorio y Nacimiento QR ${qrId}`, 'Lab. Control Calidad', lot.laboratorio.analista, w, w, 0, cfg.temp, `Aprobado -> Bin #${idx} (${fmtLbs(w)} lb) · Gramaje ${cfg.gram}g (${cfg.talla}) · SO2 ${cfg.ppm} ppm · Cert. ${cfg.cert} vig. ${cfg.certVig}`)
          ]
        };
        ids.push(qrId);
        idx++;
      }
      lot.laboratorio.binesGeneradosIds = ids;
      s.receptionLots.push(lot);
      return { lot, binIds: ids };
    };

    // =======================================================================
    // OP-2026-201 (50,000 lbs Entero 10/20 cajas 2 lbs) — 5 STAGED LOTS
    // =======================================================================
    // Lote 1: Recién aprobado en Laboratorio (10,000 lbs -> 5 Bines de 2,000 lbs disponibles)
    const l1 = seedLotWithBins({
      lotId: 'EXP26501', opId: 'OP-2026-201', granja: 'Camaronera Santa Elena S.A.', codigoINP: 'INP-SE-0412',
      piscina: 'P-14', sector: 'Sector Norte', guiaFicha: 'GR-2026-0421', placa: 'GSK-4821',
      cert: 'ASC', certCod: 'ASC-EC-2024-8821', certVig: '2027-06-30',
      rem: 10180, rec: 10000, gram: 48.6, ppm: 39, temp: 2.1, talla: '10/20', pres: 'Entero 10/20', cajLbs: 2,
      binWeight: 2000, consumedAll: false, tLlegada: '2026-12-12T20:10:00.000Z', tLab: '2026-12-12T20:55:00.000Z'
    });

    // Lote 2: En Proceso (10,000 lbs -> QR-PRC-2026-0001: 9,600 lbs WIP, 400 lb merma)
    const l2 = seedLotWithBins({
      lotId: 'EXP26502', opId: 'OP-2026-201', granja: 'Acuícola Golfo Sur Cía. Ltda.', codigoINP: 'INP-GS-0194',
      piscina: 'P-07', sector: 'Sector Puná', guiaFicha: 'GR-2026-0422', placa: 'GTD-9104',
      cert: 'ASC', certCod: 'ASC-EC-2025-1109', certVig: '2027-04-15',
      rem: 10150, rec: 10000, gram: 48.2, ppm: 42, temp: 2.3, talla: '10/20', pres: 'Entero 10/20', cajLbs: 2,
      binWeight: 2500, consumedAll: true, tLlegada: '2026-12-12T14:20:00.000Z', tLab: '2026-12-12T15:00:00.000Z'
    });
    s.passports['QR-PRC-2026-0001'] = {
      qrId: 'QR-PRC-2026-0001', tipo: 'LOTE_PROCESO', opId: 'OP-2026-201', etapaActual: 'PROCESO', estado: 'EN_PROCESO',
      parentLinks: l2.binIds.map(id => ({ qrId: id, lbsConsumidas: 2500 })),
      origen: null, laboratorio: null,
      pesos: { brutoLbs: 10000, taraLbs: 0, netoInicialLbs: 9600, consumidoLbs: 0, disponibleLbs: 9600, mermaLbs: 400, rendimientoPct: 96.0 },
      detalleTecnico: { linea: 'Entero', presentacion: 'Entero 10/20', talla: '10/20', operacion: 'Clasificación Entero HOSO', cajetaLbs: 2, operario: 'Sup. R. Morales' },
      eventos: [
        makeEvt('EVT-P-201-1', '2026-12-12T16:40:00.000Z', 'PROCESO', 'Estación 1: Ingreso a Proceso (Línea Entero #1)', 'Línea Entero #1', 'Sup. R. Morales', 10000, 9600, 400, 2.9, 'Consumo 4 Bines de EXP26502 (10,000 lb) -> 9,600 lb Entero 10/20 · Rendimiento 96.0% · Merma 400 lb')
      ]
    };

    // Lote 3: En Proceso + Reproceso (10,000 lbs -> PRC-0002: 9,600 lb -> 8,400 lb disponibles + 1,200 lb a REP-0001 -> 1,116 lb recuperadas / 84 lb merma)
    const l3 = seedLotWithBins({
      lotId: 'EXP26503', opId: 'OP-2026-201', granja: 'Camaronera Santa Elena S.A.', codigoINP: 'INP-SE-0412',
      piscina: 'P-18', sector: 'Sector Sur', guiaFicha: 'GR-2026-0423', placa: 'GSK-4821',
      cert: 'ASC', certCod: 'ASC-EC-2024-8821', certVig: '2027-06-30',
      rem: 10200, rec: 10000, gram: 47.9, ppm: 45, temp: 2.4, talla: '10/20', pres: 'Entero 10/20', cajLbs: 2,
      binWeight: 2500, consumedAll: true, tLlegada: '2026-12-12T10:15:00.000Z', tLab: '2026-12-12T10:55:00.000Z'
    });
    s.passports['QR-PRC-2026-0002'] = {
      qrId: 'QR-PRC-2026-0002', tipo: 'LOTE_PROCESO', opId: 'OP-2026-201', etapaActual: 'PROCESO', estado: 'EN_PROCESO',
      parentLinks: l3.binIds.map(id => ({ qrId: id, lbsConsumidas: 2500 })),
      origen: null, laboratorio: null,
      pesos: { brutoLbs: 10000, taraLbs: 0, netoInicialLbs: 9600, consumidoLbs: 1200, disponibleLbs: 8400, mermaLbs: 400, rendimientoPct: 96.0 },
      detalleTecnico: { linea: 'Entero', presentacion: 'Entero 10/20', talla: '10/20', operacion: 'Clasificación Entero HOSO', cajetaLbs: 2, operario: 'Sup. R. Morales' },
      eventos: [
        makeEvt('EVT-P-201-2', '2026-12-12T12:30:00.000Z', 'PROCESO', 'Estación 1: Ingreso a Proceso (Línea Entero #2)', 'Línea Entero #2', 'Sup. R. Morales', 10000, 9600, 400, 3.0, 'Consumo 4 Bines de EXP26503 (10,000 lb) -> 9,600 lb · 1,200 lb derivadas a Reproceso')
      ]
    };
    s.passports['QR-REP-2026-0001'] = {
      qrId: 'QR-REP-2026-0001', tipo: 'REPROCESO', opId: 'OP-2026-201', etapaActual: 'REPROCESO', estado: 'EN_PROCESO',
      parentLinks: [{ qrId: 'QR-PRC-2026-0002', lbsConsumidas: 1200 }],
      origen: null, laboratorio: null,
      pesos: { brutoLbs: 1200, taraLbs: 0, netoInicialLbs: 1116, consumidoLbs: 0, disponibleLbs: 1116, mermaLbs: 84, rendimientoPct: 93.0 },
      detalleTecnico: { linea: 'Entero', presentacion: 'Entero 10/20', talla: '10/20', motivoReproceso: 'Reclasificación de uniformidad por talla 10/20', cajetaLbs: 2, operario: 'Sup. P. Castro' },
      eventos: [
        makeEvt('EVT-REP-201-1', '2026-12-12T14:45:00.000Z', 'REPROCESO', 'Reproceso y Recuperación de Uniformidad', 'Mesa Reproceso #1', 'Sup. P. Castro', 1200, 1116, 84, 2.7, 'Origen QR-PRC-2026-0002 (1,200 lb) -> 1,116 lb recuperadas (93.0%) · Merma exacta 84 lb')
      ]
    };

    // Lote 4: En Congelación (Túneles y Salmuera — 10,000 lbs -> 2 tandas de 4,800 lbs = 2,400 cajas de 2 lbs c/u)
    const l4 = seedLotWithBins({
      lotId: 'EXP26504', opId: 'OP-2026-201', granja: 'Langostinera del Estuario S.A.', codigoINP: 'INP-LE-0309',
      piscina: 'P-09', sector: 'Sector Naranjal', guiaFicha: 'GR-2026-0424', placa: 'GXH-7740',
      cert: 'ASC', certCod: 'ASC-EC-2025-4410', certVig: '2027-07-15',
      rem: 10160, rec: 10000, gram: 49.0, ppm: 36, temp: 2.0, talla: '10/20', pres: 'Entero 10/20', cajLbs: 2,
      binWeight: 2500, consumedAll: true, tLlegada: '2026-12-12T06:20:00.000Z', tLab: '2026-12-12T07:05:00.000Z'
    });
    s.passports['CAJ-26201-01'] = {
      qrId: 'CAJ-26201-01', tipo: 'CAJETA', opId: 'OP-2026-201', etapaActual: 'CONGELACION', estado: 'CONGELANDO',
      parentLinks: [{ qrId: l4.binIds[0], lbsConsumidas: 2500 }, { qrId: l4.binIds[1], lbsConsumidas: 2500 }],
      origen: null, laboratorio: null,
      pesos: { brutoLbs: 5000, taraLbs: 0, netoInicialLbs: 4800, consumidoLbs: 0, disponibleLbs: 4800, mermaLbs: 200, rendimientoPct: 96.0 },
      detalleTecnico: {
        linea: 'Entero', presentacion: 'Entero 10/20 · Caja 2 lbs', talla: '10/20',
        cajetaLbs: 2, cajetasCantidad: 2400, mastersEquivalentes: 240,
        metodoCongelacion: 'SALMUERA', equipoCongelacion: 'Máquina de Salmuera #1', glaseoPct: 10,
        operario: 'Op. E. Loor', fechaEmpaque: '2026-12-12T17:10:00.000Z'
      },
      eventos: [
        makeEvt('EVT-C-201-1', '2026-12-12T17:10:00.000Z', 'CONGELACION', 'Estación 2B: Empaque y Congelación Salmuera (2,400 cajas de 2 lbs)', 'Máquina de Salmuera #1', 'Op. E. Loor', 5000, 4800, 200, -15.0, 'Origen BIN-EXP26504-01 + 02 (5,000 lb) -> 4,800 lb netas = 2,400 cajas de 2 lbs · En congelación por salmuera')
      ]
    };
    s.passports['CAJ-26201-02'] = {
      qrId: 'CAJ-26201-02', tipo: 'CAJETA', opId: 'OP-2026-201', etapaActual: 'CONGELACION', estado: 'CONGELANDO',
      parentLinks: [{ qrId: l4.binIds[2], lbsConsumidas: 2500 }, { qrId: l4.binIds[3], lbsConsumidas: 2500 }],
      origen: null, laboratorio: null,
      pesos: { brutoLbs: 5000, taraLbs: 0, netoInicialLbs: 4800, consumidoLbs: 0, disponibleLbs: 4800, mermaLbs: 200, rendimientoPct: 96.0 },
      detalleTecnico: {
        linea: 'Entero', presentacion: 'Entero 10/20 · Caja 2 lbs', talla: '10/20',
        cajetaLbs: 2, cajetasCantidad: 2400, mastersEquivalentes: 240,
        metodoCongelacion: 'TUNEL', equipoCongelacion: 'Túnel Aire Forzado #1', glaseoPct: 10,
        operario: 'Op. F. Navas', fechaEmpaque: '2026-12-12T18:00:00.000Z'
      },
      eventos: [
        makeEvt('EVT-C-201-2', '2026-12-12T18:00:00.000Z', 'CONGELACION', 'Estación 2A: Empaque y Congelación Túnel #1 (2,400 cajas de 2 lbs)', 'Túnel Aire Forzado #1', 'Op. F. Navas', 5000, 4800, 200, -29.2, 'Origen BIN-EXP26504-03 + 04 (5,000 lb) -> 4,800 lb netas = 2,400 cajas de 2 lbs · En congelación por aire forzado')
      ]
    };

    // Lote 5: En Cámara de Frío con recorrido acumulado completo (10,000 lbs -> 9,600 lbs = 4,800 cajas de 2 lbs en Cámara 2 - Estante B3)
    const l5 = seedLotWithBins({
      lotId: 'EXP26505', opId: 'OP-2026-201', granja: 'Acuícola Puná Norte S.A.', codigoINP: 'INP-PN-0618',
      piscina: 'P-11', sector: 'Sector Isla Puná', guiaFicha: 'GR-2026-0425', placa: 'GMA-6120',
      cert: 'ASC', certCod: 'ASC-EC-2025-7704', certVig: '2027-08-30',
      rem: 10160, rec: 10000, gram: 48.8, ppm: 38, temp: 2.1, talla: '10/20', pres: 'Entero 10/20', cajLbs: 2,
      binWeight: 2500, consumedAll: true, tLlegada: '2026-12-11T08:00:00.000Z', tLab: '2026-12-11T08:45:00.000Z'
    });
    s.passports['CAJ-26201-03'] = {
      qrId: 'CAJ-26201-03', tipo: 'CAJETA', opId: 'OP-2026-201', etapaActual: 'CAMARA_FRIO', estado: 'ALMACENADO',
      parentLinks: l5.binIds.map(id => ({ qrId: id, lbsConsumidas: 2500 })),
      origen: null, laboratorio: null,
      pesos: { brutoLbs: 10000, taraLbs: 0, netoInicialLbs: 9600, consumidoLbs: 0, disponibleLbs: 9600, mermaLbs: 400, rendimientoPct: 96.0 },
      detalleTecnico: {
        linea: 'Entero', presentacion: 'Entero 10/20 · Caja 2 lbs', talla: '10/20',
        cajetaLbs: 2, cajetasCantidad: 4800, mastersEquivalentes: 480,
        metodoCongelacion: 'SALMUERA', equipoCongelacion: 'Máquina de Salmuera #1', glaseoPct: 10,
        operario: 'Op. E. Loor', fechaEmpaque: '2026-12-11T13:20:00.000Z',
        camara: 'Cámara 2', ubicacionRack: 'Estante B3'
      },
      eventos: [
        makeEvt('EVT-C-201-3A', '2026-12-11T11:00:00.000Z', 'PROCESO', 'Estación 1: Clasificación Línea Entero 10/20', 'Línea Entero #1', 'Sup. R. Morales', 10000, 9600, 400, 2.8, 'Consumo completo Lote EXP26505 (4 Bines = 10,000 lb) -> 9,600 lb netas · Rendimiento 96.0%'),
        makeEvt('EVT-C-201-3B', '2026-12-11T13:20:00.000Z', 'CONGELACION', 'Estación 2B: Empaque (4,800 cajas de 2 lbs) y Congelación Salmuera', 'Máquina de Salmuera #1', 'Op. E. Loor', 9600, 9600, 0, -15.0, '4,800 cajas de 2 lbs (480 Masters) · Glaseo 10% · Ingreso a Salmuera Continua #1'),
        makeEvt('EVT-C-201-3C', '2026-12-11T17:45:00.000Z', 'CAMARA_FRIO', 'Estación 3: Ingreso a Cámara de Frío (Cámara 2 - Estante B3)', 'Cámara 2 - Estante B3', 'Op. K. Suárez', 9600, 9600, 0, -19.8, 'Congelación certificada (-19.8 °C núcleo). Listo para embarque y trazabilidad Acosux.')
      ]
    };

    // =======================================================================
    // OP-2026-202 (12,000 lbs Cola IQF 41/50 cajas 4 lbs) — YA EMBARCADA LISTA PARA ACOSUX
    // =======================================================================
    const l6 = seedLotWithBins({
      lotId: 'EXP26506', opId: 'OP-2026-202', granja: 'Finca Mar Azul S.A.', codigoINP: 'INP-MA-0721',
      piscina: 'P-22', sector: 'Sector Taura', guiaFicha: 'GR-2026-0426', placa: 'GBA-3318',
      cert: 'BAP 4-Star', certCod: 'BAP-F10924-EC', certVig: '2027-08-20',
      rem: 10180, rec: 10000, gram: 18.2, ppm: 44, temp: 2.4, talla: '41/50', pres: 'Cola IQF 41/50', cajLbs: 4,
      binWeight: 2500, consumedAll: true, tLlegada: '2026-12-10T08:15:00.000Z', tLab: '2026-12-10T09:00:00.000Z'
    });
    const l7 = seedLotWithBins({
      lotId: 'EXP26507', opId: 'OP-2026-202', granja: 'Acuícola Golfo Sur Cía. Ltda.', codigoINP: 'INP-GS-0194',
      piscina: 'P-03', sector: 'Sector Puná', guiaFicha: 'GR-2026-0427', placa: 'GTD-9104',
      cert: 'BAP 4-Star', certCod: 'BAP-F11082-EC', certVig: '2027-09-10',
      rem: 8600, rec: 8460, gram: 18.5, ppm: 41, temp: 2.2, talla: '41/50', pres: 'Cola IQF 41/50', cajLbs: 4,
      binWeight: 2820, consumedAll: true, tLlegada: '2026-12-10T11:30:00.000Z', tLab: '2026-12-10T12:10:00.000Z'
    });

    s.passports['CAJ-26202-01'] = {
      qrId: 'CAJ-26202-01', tipo: 'CAJETA', opId: 'OP-2026-202', etapaActual: 'DESPACHADO', estado: 'DESPACHADO',
      parentLinks: l6.binIds.map(id => ({ qrId: id, lbsConsumidas: 2500 })),
      origen: null, laboratorio: null,
      pesos: { brutoLbs: 10000, taraLbs: 0, netoInicialLbs: 6500, consumidoLbs: 6500, disponibleLbs: 0, mermaLbs: 3500, rendimientoPct: 65.0 },
      detalleTecnico: {
        linea: 'IQF', presentacion: 'Cola IQF 41/50 · Caja 4 lbs', talla: '41/50',
        cajetaLbs: 4, cajetasCantidad: 1625, mastersEquivalentes: 163,
        metodoCongelacion: 'TUNEL', equipoCongelacion: 'Túnel IQF Espiral #3', glaseoPct: 15,
        operario: 'Op. F. Navas', fechaEmpaque: '2026-12-10T15:30:00.000Z',
        camara: 'Cámara 1', ubicacionRack: 'Estante A1', contenedorNum: 'MSKU-849210-6'
      },
      eventos: [
        makeEvt('EVT-202-1A', '2026-12-10T13:10:00.000Z', 'PROCESO', 'Estación 1: Descabezado y Pelado IQF', 'Línea IQF #1', 'Sup. D. Vera', 10000, 6500, 3500, 3.0, 'Lote EXP26506 (10,000 lb) -> 6,500 lb Cola IQF 41/50 · Rendimiento 65.0% · Merma cabeza 3,500 lb'),
        makeEvt('EVT-202-1B', '2026-12-10T15:30:00.000Z', 'CONGELACION', 'Estación 2A: Empaque (1,625 cajas de 4 lbs) y Túnel IQF #3', 'Túnel IQF Espiral #3', 'Op. F. Navas', 6500, 6500, 0, -31.5, '1,625 cajetas de 4 lbs (6,500 lb netas) · Glaseo 15%'),
        makeEvt('EVT-202-1C', '2026-12-10T19:40:00.000Z', 'CAMARA_FRIO', 'Estación 3: Ingreso a Cámara de Frío', 'Cámara 1 - Estante A1', 'Op. K. Suárez', 6500, 6500, 0, -20.1, 'Estibado en Cámara 1 - Estante A1 (-20.1 °C).'),
        makeEvt('EVT-202-1D', '2026-12-12T20:15:00.000Z', 'CONTENEDOR', 'Estación 4: Salida de Cámara y Embarque MSKU-849210-6', 'Andén Embarque 1 · MSKU-849210-6', 'Coord. L. Quintero', 6500, 6500, 0, -20.0, 'Baja de inventario en Cámara 1 y carga en Reefer MSKU-849210-6.'),
        makeEvt('EVT-202-1E', '2026-12-12T22:15:00.000Z', 'DESPACHADO', 'Cierre de Ciclo Físico — Contenedor MSKU-849210-6 Despachado', 'Salida Planta -> Miami, EE.UU.', 'Ing. Carlos Mendoza', 6500, 6500, 0, -20.0, 'Precintado con Sello Naviero ML-EC-774910 / Aduana SENAE-26-59201.')
      ]
    };

    s.passports['CAJ-26202-02'] = {
      qrId: 'CAJ-26202-02', tipo: 'CAJETA', opId: 'OP-2026-202', etapaActual: 'DESPACHADO', estado: 'DESPACHADO',
      parentLinks: l7.binIds.map(id => ({ qrId: id, lbsConsumidas: 2820 })),
      origen: null, laboratorio: null,
      pesos: { brutoLbs: 8460, taraLbs: 0, netoInicialLbs: 5500, consumidoLbs: 5500, disponibleLbs: 0, mermaLbs: 2960, rendimientoPct: 65.0 },
      detalleTecnico: {
        linea: 'IQF', presentacion: 'Cola IQF 41/50 · Caja 4 lbs', talla: '41/50',
        cajetaLbs: 4, cajetasCantidad: 1375, mastersEquivalentes: 138,
        metodoCongelacion: 'TUNEL', equipoCongelacion: 'Túnel IQF Espiral #3', glaseoPct: 15,
        operario: 'Op. F. Navas', fechaEmpaque: '2026-12-10T18:20:00.000Z',
        camara: 'Cámara 1', ubicacionRack: 'Estante A2', contenedorNum: 'MSKU-849210-6'
      },
      eventos: [
        makeEvt('EVT-202-2A', '2026-12-10T16:10:00.000Z', 'PROCESO', 'Estación 1: Descabezado y Pelado IQF', 'Línea IQF #1', 'Sup. D. Vera', 8460, 5500, 2960, 3.0, 'Lote EXP26507 (8,460 lb) -> 5,500 lb Cola IQF 41/50 · Rendimiento 65.0% · Merma cabeza 2,960 lb'),
        makeEvt('EVT-202-2B', '2026-12-10T18:20:00.000Z', 'CONGELACION', 'Estación 2A: Empaque (1,375 cajas de 4 lbs) y Túnel IQF #3', 'Túnel IQF Espiral #3', 'Op. F. Navas', 5500, 5500, 0, -31.8, '1,375 cajetas de 4 lbs (5,500 lb netas) · Glaseo 15%'),
        makeEvt('EVT-202-2C', '2026-12-10T22:30:00.000Z', 'CAMARA_FRIO', 'Estación 3: Ingreso a Cámara de Frío', 'Cámara 1 - Estante A2', 'Op. K. Suárez', 5500, 5500, 0, -20.2, 'Estibado en Cámara 1 - Estante A2 (-20.2 °C). Completa 100% de OP-2026-202.'),
        makeEvt('EVT-202-2D', '2026-12-12T20:30:00.000Z', 'CONTENEDOR', 'Estación 4: Salida de Cámara y Embarque MSKU-849210-6', 'Andén Embarque 1 · MSKU-849210-6', 'Coord. L. Quintero', 5500, 5500, 0, -20.0, 'Baja de inventario en Cámara 1 y carga en Reefer MSKU-849210-6.'),
        makeEvt('EVT-202-2E', '2026-12-12T22:15:00.000Z', 'DESPACHADO', 'Cierre de Ciclo Físico — Contenedor MSKU-849210-6 Despachado', 'Salida Planta -> Miami, EE.UU.', 'Ing. Carlos Mendoza', 5500, 5500, 0, -20.0, 'Precintado con Sello Naviero ML-EC-774910 / Aduana SENAE-26-59201.')
      ]
    };

    s.passports['QR-CNT-2026-0001'] = {
      qrId: 'QR-CNT-2026-0001', tipo: 'CONTENEDOR', opId: 'OP-2026-202', etapaActual: 'DESPACHADO', estado: 'DESPACHADO',
      parentLinks: [
        { qrId: 'CAJ-26202-01', lbsConsumidas: 6500 },
        { qrId: 'CAJ-26202-02', lbsConsumidas: 5500 }
      ],
      origen: null, laboratorio: null,
      pesos: { brutoLbs: 12000, taraLbs: 0, netoInicialLbs: 12000, consumidoLbs: 0, disponibleLbs: 12000, mermaLbs: 0, rendimientoPct: 100 },
      detalleTecnico: {
        presentacion: 'Cola IQF 41/50 · Caja 4 lbs', talla: '41/50',
        contenedorNum: 'MSKU-849210-6', selloNaviero: 'ML-EC-774910', selloAduana: 'SENAE-26-59201',
        naviera: 'Maersk Line · M/V Guayaquil Express', puertoDestino: 'Miami, EE.UU.',
        booking: 'BKG-GYE-261490', tempSetpointC: -20.0
      },
      eventos: [
        makeEvt('EVT-CNT-202-1', '2026-12-12T20:15:00.000Z', 'CONTENEDOR', 'Estiba Completa OP-2026-202 (3,000 cajas / 12,000 lb)', 'Andén Embarque 1', 'Coord. L. Quintero', 12000, 12000, 0, -20.0, 'Cargado CAJ-26202-01 (6,500 lb) + CAJ-26202-02 (5,500 lb) = 3,000 cajetas de 4 lbs.'),
        makeEvt('EVT-CNT-202-2', '2026-12-12T22:15:00.000Z', 'DESPACHADO', 'Cierre de Sellos y Despacho a Puerto (Listo para Acosux)', 'Salida Planta -> Miami, EE.UU.', 'Ing. Carlos Mendoza', 12000, 12000, 0, -20.0, 'Contenedor MSKU-849210-6 sellado (ML-EC-774910 / SENAE-26-59201). OP-2026-202 marcada Embarcada - Lista para Acosux.')
      ]
    };

    // Sort receptionLots newest first
    s.receptionLots.reverse();

    // Acosux Accounting Queue
    s.acosuxQueue = [
      {
        id: 'ACX-DOC-0001', fecha: '2026-12-10T12:20:00.000Z', tipo: 'INGRESO_MP', opId: 'OP-2026-202',
        documentoRef: 'EXP26506 + EXP26507', qrIds: [...l6.binIds, ...l7.binIds],
        libras: 18460, costoUnitarioUsd: 2.52, montoTotalUsd: 46519.20,
        cuentaDebe: '1.1.03.01 Inventario MP Camarón Entero', cuentaHaber: '2.1.01.04 Proveedores Camaroneros',
        centroCosto: 'CC-REC-01', estado: 'SINCRONIZADO', comprobanteAcosux: 'ACX-2026-084211',
        sincronizadoEn: '2026-12-10T12:22:05.000Z', hashIntegridad: computeHash('ACX-DOC-0001|OP-2026-202|46519.20')
      },
      {
        id: 'ACX-DOC-0002', fecha: '2026-12-11T17:50:00.000Z', tipo: 'INGRESO_PT', opId: 'OP-2026-201',
        documentoRef: 'CAJ-26201-03', qrIds: ['CAJ-26201-03'],
        libras: 9600, costoUnitarioUsd: 3.45, montoTotalUsd: 33120.00,
        cuentaDebe: '1.1.03.04 Producto Terminado Cámara Frío', cuentaHaber: '1.1.03.02 Producto en Proceso (WIP)',
        centroCosto: 'CC-FRIO-C2', estado: 'PENDIENTE', comprobanteAcosux: null,
        sincronizadoEn: null, hashIntegridad: computeHash('ACX-DOC-0002|CAJ-26201-03|33120.00')
      },
      {
        id: 'ACX-DOC-0003', fecha: '2026-12-12T22:16:00.000Z', tipo: 'DESPACHO_EXP', opId: 'OP-2026-202',
        documentoRef: 'MSKU-849210-6 (OP-2026-202)', qrIds: ['QR-CNT-2026-0001', 'CAJ-26202-01', 'CAJ-26202-02'],
        libras: 12000, costoUnitarioUsd: 4.35, montoTotalUsd: 52200.00,
        cuentaDebe: '5.1.01.01 Costo de Ventas Exportación Camarón', cuentaHaber: '1.1.03.04 Producto Terminado Cámara Frío',
        centroCosto: 'CC-EXP-01', estado: 'PENDIENTE', comprobanteAcosux: null,
        sincronizadoEn: null, hashIntegridad: computeHash('ACX-DOC-0003|MSKU-849210-6|52200.00')
      }
    ];

    addAuditSeed('2026-12-10T09:00:00.000Z', 'LABORATORIO', 'INFO', 'Q.F. Andrea Paredes', 'EXP26506', 'APROBACION_Y_BINES', 'Lote EXP26506 (10,000 lb) aprobado para OP-2026-202 -> 4 Bines QR emitidos.');
    addAuditSeed('2026-12-11T17:45:00.000Z', 'TERMINAL', 'INFO', 'Op. K. Suárez', 'CAJ-26201-03', 'ESTACION_3_CAMARA', 'CAJ-26201-03 (4,800 cajas de 2 lbs / 9,600 lb) almacenado en Cámara 2 - Estante B3 (-19.8 °C).');
    addAuditSeed('2026-12-12T14:45:00.000Z', 'REPROCESO', 'INFO', 'Sup. P. Castro', 'QR-REP-2026-0001', 'REGISTRO_REPROCESO', 'Reproceso de 1,200 lb desde QR-PRC-2026-0002 -> 1,116 lb recuperadas (93.0%, merma exacta 84 lb).');
    addAuditSeed('2026-12-12T18:00:00.000Z', 'EMPAQUE', 'INFO', 'Op. F. Navas', 'CAJ-26201-02', 'EMPAQUE_CAJETAS', 'Lote EXP26504 dividido en Salmuera #1 (2,400 cajas) y Túnel #1 (2,400 cajas) para OP-2026-201.');
    addAuditSeed('2026-12-12T20:55:00.000Z', 'LABORATORIO', 'INFO', 'Q.F. Andrea Paredes', 'EXP26501', 'APROBACION_Y_BINES', 'Lote EXP26501 (10,000 lb) recién aprobado en Laboratorio -> 5 Bines QR listos para línea.');
    addAuditSeed('2026-12-12T22:15:00.000Z', 'EMBARQUES', 'INFO', 'Ing. Carlos Mendoza', 'QR-CNT-2026-0001', 'DESPACHO_CONTENEDOR', 'Contenedor MSKU-849210-6 despachado (3,000 cajas / 12,000 lb). OP-2026-202 marcada Embarcada - Lista para Acosux.');

    return s;
  }

  // =========================================================================
  // 5. CORE MES / ERP DOMAIN ENGINE & CUMULATIVE QR PASSPORT RESOLVER
  // =========================================================================
  let state = null;

  const Engine = {
    checkCertValidity(certVigencia) {
      if (!certVigencia) return { status: 'SIN_CERT', label: 'Sin vigencia', daysLeft: -999, valid: false };
      const now = new Date(todayISO() + 'T00:00:00Z');
      const exp = new Date(certVigencia + 'T00:00:00Z');
      const daysLeft = Math.round((exp - now) / 86400000);
      if (daysLeft < 0) return { status: 'VENCIDA', label: `Vencida (${Math.abs(daysLeft)}d)`, daysLeft, valid: false };
      if (daysLeft <= 30) return { status: 'POR_VENCER', label: `Vence en ${daysLeft}d`, daysLeft, valid: true };
      return { status: 'VIGENTE', label: `Vigente (${daysLeft}d)`, daysLeft, valid: true };
    },

    logAudit(modulo, nivel, operador, entidad, accion, mensaje) {
      const timestamp = new Date().toISOString();
      const prevHash = state.auditLog.length ? state.auditLog[state.auditLog.length - 1].hash : 'GENESIS';
      const seq = state.auditLog.length + 1;
      const hash = computeHash(`${seq}|${timestamp}|${modulo}|${entidad}|${accion}|${mensaje}|${prevHash}`);
      state.auditLog.push({ seq, timestamp, modulo, nivel, operador, entidad, accion, mensaje, prevHash, hash });
      state.counters.audit = seq;
    },

    verifyAuditChain() {
      let validCount = 0, brokenAt = null;
      for (let i = 0; i < state.auditLog.length; i++) {
        const item = state.auditLog[i];
        const expectedPrev = i === 0 ? 'GENESIS' : state.auditLog[i - 1].hash;
        const recomputed = computeHash(`${item.seq}|${item.timestamp}|${item.modulo}|${item.entidad}|${item.accion}|${item.mensaje}|${expectedPrev}`);
        if (item.prevHash !== expectedPrev || item.hash !== recomputed) { brokenAt = item.seq; break; }
        validCount++;
      }
      return { ok: brokenAt === null, total: state.auditLog.length, validCount, brokenAt };
    },

    isDuplicateId(kind, value) {
      const v = String(value || '').trim().toUpperCase();
      if (!v) return false;
      if (kind === 'OP') return state.ordenesProduccion.some(o => o.id.toUpperCase() === v);
      if (kind === 'LOT') return state.receptionLots.some(l => l.lotId.toUpperCase() === v);
      if (kind === 'QR') return Boolean(state.passports[v]) || Object.keys(state.passports).some(k => k.toUpperCase() === v);
      if (kind === 'CONTENEDOR') return Object.values(state.passports).some(p => p.tipo === 'CONTENEDOR' && (p.detalleTecnico?.contenedorNum || '').toUpperCase() === v);
      if (kind === 'ACOSUX_REF') return state.acosuxQueue.some(a => a.id.toUpperCase() === v);
      return false;
    },

    nextCode(prefix, counterKey, pad = 4) {
      let num = (state.counters[counterKey] || 0) + 1;
      let code = `${prefix}${String(num).padStart(pad, '0')}`;
      while (this.isDuplicateId('QR', code) || this.isDuplicateId('OP', code) || this.isDuplicateId('ACOSUX_REF', code)) {
        num++;
        code = `${prefix}${String(num).padStart(pad, '0')}`;
      }
      state.counters[counterKey] = num;
      return code;
    },

    // CUMULATIVE QR PASSPORT RESOLVER ("PASAPORTE DIGITAL VIVO")
    resolveFullLineage(qrId) {
      const target = state.passports[qrId];
      if (!target) return null;

      const visited = new Set();
      const ancestors = [];
      const origins = [];
      const labReports = [];
      const certChecks = [];
      const timeline = [];
      const seenEvents = new Set();

      const dfs = (id, depth) => {
        if (visited.has(id)) return;
        visited.add(id);
        const node = state.passports[id];
        if (!node) return;
        for (const link of (node.parentLinks || [])) dfs(link.qrId, depth + 1);
        if (id !== qrId) ancestors.push({ passport: node, depth });
        if (node.origen) {
          origins.push({ qrId: node.qrId, ...node.origen });
          certChecks.push({
            qrId: node.qrId,
            certificacion: node.origen.certificacion,
            certCodigo: node.origen.certCodigo,
            certVigencia: node.origen.certVigencia,
            ...this.checkCertValidity(node.origen.certVigencia)
          });
        }
        if (node.laboratorio && node.laboratorio.completado) {
          labReports.push({ qrId: node.qrId, ...node.laboratorio });
        }
        for (const ev of (node.eventos || [])) {
          const key = `${node.qrId}|${ev.id}`;
          if (!seenEvents.has(key)) {
            seenEvents.add(key);
            timeline.push({ ...ev, sourceQrId: node.qrId, sourceTipo: node.tipo, isCurrentUnit: node.qrId === qrId });
          }
        }
      };

      dfs(qrId, 0);
      timeline.sort((a, b) => new Date(a.timestamp) - new Date(b.timestamp));

      const descendants = Object.values(state.passports)
        .filter(p => (p.parentLinks || []).some(l => l.qrId === qrId))
        .map(p => {
          const link = p.parentLinks.find(l => l.qrId === qrId);
          return { qrId: p.qrId, tipo: p.tipo, etapaActual: p.etapaActual, estado: p.estado, lbsConsumidas: link.lbsConsumidas };
        });

      const relatedIds = new Set([qrId, ...ancestors.map(a => a.passport.qrId)]);
      const acosuxDocs = state.acosuxQueue.filter(a => (a.qrIds || []).some(id => relatedIds.has(id)));
      const allCertsValid = certChecks.length === 0 ? true : certChecks.every(c => c.valid);
      const anyCertWarning = certChecks.some(c => c.status === 'POR_VENCER');
      const op = state.ordenesProduccion.find(o => o.id === target.opId) || null;

      // Compute Total Accumulated Time in Plant (from earliest harvest/reception event to final dispatch or now)
      const startTs = timeline.length ? new Date(timeline[0].timestamp).getTime() : Date.now();
      const isClosed = target.etapaActual === 'DESPACHADO' || target.estado === 'DESPACHADO';
      const endTs = isClosed && timeline.length ? new Date(timeline[timeline.length - 1].timestamp).getTime() : Date.now();
      const totalPlantTimeMs = Math.max(0, endTs - startTs);
      const totalPlantTimeLabel = fmtDuration(totalPlantTimeMs);

      const stagesReached = new Set(timeline.map(ev => ev.etapa));
      stagesReached.add(target.etapaActual);
      const originLotIds = [...new Set(origins.map(o => o.lotId).filter(Boolean))];

      return {
        passport: target, op, ancestors, descendants, origins, originLotIds, labReports,
        certChecks, allCertsValid, anyCertWarning, timeline, acosuxDocs,
        totalPlantTimeMs, totalPlantTimeLabel, stagesReached
      };
    },

    canEnterExportLine(qrId) {
      const p = state.passports[qrId];
      if (!p) return { ok: false, reason: 'Pasaporte QR no encontrado.' };
      if (p.pesos.disponibleLbs <= 0) return { ok: false, reason: `Saldo agotado en ${qrId}.` };
      if (p.estado === 'RECHAZADO' || p.estado === 'CUARENTENA') {
        return { ok: false, reason: `${qrId} está bloqueado (${p.estado}).` };
      }
      if (p.tipo === 'BIN') {
        if (!p.laboratorio || p.laboratorio.dictamen !== 'APROBADO') {
          return { ok: false, reason: `${qrId} requiere aprobación vigente de Laboratorio.` };
        }
      }
      const lineage = this.resolveFullLineage(qrId);
      if (!lineage.allCertsValid) {
        const bad = lineage.certChecks.find(c => !c.valid);
        return { ok: false, reason: `Certificación ${bad.certificacion} vencida (${bad.certVigencia}) en origen ${bad.qrId}.` };
      }
      return { ok: true };
    },

    // =======================================================================
    // 1. ÓRDENES DE PRODUCCIÓN
    // =======================================================================
    async createOP(payload) {
      const id = (payload.id || '').trim().toUpperCase();
      if (!id) return { ok: false, error: 'El código de Orden de Producción es obligatorio.' };
      if (this.isDuplicateId('OP', id)) {
        this.logAudit('ORDENES', 'VALIDACION', state.meta.operadorActivo, id, 'BLOQUEO_DUPLICADO', `Intento bloqueado de registrar OP duplicada: ${id}.`);
        await StorageEngine.save(state);
        return { ok: false, error: `ID duplicado bloqueado: la Orden ${id} ya existe.` };
      }
      const lbs = Number(payload.librasMeta);
      const cajetaLbs = Number(payload.presentacionCajetaLbs) === 4 ? 4 : 2;
      if (!lbs || lbs <= 0) return { ok: false, error: 'Las libras solicitadas deben ser mayores a 0.' };

      const producto = payload.producto || 'Entero';
      const talla = payload.tallaObjetivo || '10/20';
      const productoTalla = `${producto} ${talla}`;
      const op = {
        id,
        cliente: payload.cliente.trim(),
        destino: payload.destino.trim(),
        producto,
        tallaObjetivo: talla,
        productoTalla,
        librasMeta: lbs,
        presentacionCajetaLbs: cajetaLbs,
        cajetasMeta: Math.floor(lbs / cajetaLbs),
        certificacionRequerida: payload.certificacionRequerida || 'ASC',
        fechaEntrega: payload.fechaEntrega,
        estado: 'ACTIVA',
        creadoEn: new Date().toISOString()
      };
      state.ordenesProduccion.unshift(op);
      const opMatch = id.match(/(\d+)$/);
      if (opMatch) state.counters.op = Math.max(state.counters.op || 0, Number(opMatch[1]));
      this.logAudit('ORDENES', 'INFO', state.meta.operadorActivo, id, 'CREACION_OP', `Orden creada para ${op.cliente} (${fmtLbs(lbs)} lb · ${productoTalla} · Cajeta ${cajetaLbs} lbs = ${fmtInt(op.cajetasMeta)} cajas · Cert. ${op.certificacionRequerida}).`);
      await StorageEngine.save(state);
      return { ok: true, op };
    },

    // =======================================================================
    // 2. RECEPCIÓN DE PESCA (LOTE) -> APROBACIÓN LABORATORIO -> NACIMIENTO DE BINES QR
    // =======================================================================
    async registerReceptionLot(payload) {
      const lotId = (payload.lotId || '').trim().toUpperCase();
      if (!lotId) return { ok: false, error: 'El ID de Lote único es obligatorio.' };
      if (this.isDuplicateId('LOT', lotId)) {
        this.logAudit('RECEPCION', 'VALIDACION', state.meta.operadorActivo, lotId, 'BLOQUEO_DUPLICADO', `Intento bloqueado de registrar Lote de Recepción duplicado: ${lotId}.`);
        await StorageEngine.save(state);
        return { ok: false, error: `ID duplicado bloqueado: el Lote ${lotId} ya existe en Recepción.` };
      }
      const remLbs = Number(payload.librasRemitidas);
      const recLbs = Number(payload.librasRecibidas);
      const gramajeG = Number(payload.gramajeG);
      const metabisulfitoPpm = Number(payload.metabisulfitoPpm);
      const tempC = Number(payload.temperaturaC);
      if (!remLbs || remLbs <= 0 || !recLbs || recLbs <= 0) {
        return { ok: false, error: 'Las libras remitidas y recibidas deben ser mayores a 0.' };
      }

      const certCheck = this.checkCertValidity(payload.certVigencia);
      const now = new Date().toISOString();
      const op = state.ordenesProduccion.find(o => o.id === payload.opId);
      const diffLbs = Number((remLbs - recLbs).toFixed(2));

      const lot = {
        lotId,
        opId: payload.opId,
        granja: payload.granja.trim(),
        codigoINP: (payload.codigoINP || 'INP-EC-0001').trim().toUpperCase(),
        piscina: payload.piscina.trim().toUpperCase(),
        sector: payload.sector.trim(),
        guiaFicha: payload.guiaFicha.trim().toUpperCase(),
        placaVehiculo: (payload.placaVehiculo || '').trim().toUpperCase(),
        certificacion: payload.certificacion,
        certCodigo: (payload.certCodigo || '').trim().toUpperCase(),
        certVigencia: payload.certVigencia,
        librasRemitidas: remLbs,
        librasRecibidas: recLbs,
        diferenciaTransporteLbs: diffLbs,
        gramajeG,
        metabisulfitoPpm,
        temperaturaC: tempC,
        fechaLlegada: now,
        operadorRecepcion: (payload.operador || state.meta.operadorActivo).trim(),
        estado: 'EN_LABORATORIO',
        laboratorio: {
          evaluadoEn: null,
          analista: null,
          gramajeFinalG: gramajeG,
          tallaResultante: op ? op.tallaObjetivo : '30/40',
          metabisulfitoFinalPpm: metabisulfitoPpm,
          texturaFirmePct: null,
          mudaPct: null,
          colorEscala: null,
          temperaturaFinalC: tempC,
          pesoPorBinLbs: 1000,
          binesGeneradosIds: [],
          dictamen: 'PENDIENTE',
          motivoRechazo: null,
          observaciones: ''
        }
      };

      state.receptionLots.unshift(lot);
      const lMatch = lotId.match(/(\d+)$/);
      if (lMatch) state.counters.lot = Math.max(state.counters.lot || 0, Number(lMatch[1]));
      const gMatch = lot.guiaFicha.match(/(\d+)$/);
      if (gMatch) state.counters.guia = Math.max(state.counters.guia || 0, Number(gMatch[1]));
      if (op && op.estado === 'ACTIVA') op.estado = 'EN_PROCESO';

      const warnings = [];
      if (!certCheck.valid) warnings.push(`Certificación ${lot.certificacion} vencida (${lot.certVigencia})`);
      if (metabisulfitoPpm > 100) warnings.push(`Metabisulfito inicial ${metabisulfitoPpm} ppm excede 100 ppm`);
      if (tempC > 4.5) warnings.push(`Temperatura ${tempC} °C supera 4.5 °C`);

      this.logAudit(
        'RECEPCION',
        warnings.length ? 'VALIDACION' : 'INFO',
        lot.operadorRecepcion,
        lotId,
        'LLEGADA_LOTE',
        `Lote ${lotId} registrado para ${lot.opId}: ${lot.granja}, Piscina ${lot.piscina}/${lot.sector}, Guía ${lot.guiaFicha}, Remitidas ${fmtLbs(remLbs)} lb / Recibidas ${fmtLbs(recLbs)} lb (Dif. ${fmtLbs(diffLbs)} lb), Gramaje ${gramajeG}g, SO2 ${metabisulfitoPpm} ppm.${warnings.length ? ' Alertas: ' + warnings.join('; ') : ''}`
      );
      await StorageEngine.save(state);
      return { ok: true, lot, warning: warnings.length ? warnings.join(' · ') : null };
    },

    // Lab Approval -> Generates BIN-<LOT>-01 .. BIN-<LOT>-NN OR Rejects & Locks Lot!
    async evaluateReceptionLot(payload) {
      const lot = state.receptionLots.find(l => l.lotId === payload.lotId);
      if (!lot) return { ok: false, error: 'Lote de recepción no encontrado.' };
      if (lot.estado !== 'EN_LABORATORIO') {
        return { ok: false, error: `El lote ${lot.lotId} ya fue dictaminado (${lot.estado}) y no puede re-evaluarse.` };
      }

      const gramaje = Number(payload.gramajeFinalG);
      const ppm = Number(payload.metabisulfitoFinalPpm);
      const tempC = Number(payload.temperaturaFinalC);
      const textura = Number(payload.texturaFirmePct);
      const muda = Number(payload.mudaPct);
      const pesoPorBin = Number(payload.pesoPorBinLbs);
      let dictamen = payload.dictamen === 'RECHAZADO' ? 'RECHAZADO' : 'APROBADO';
      const now = new Date().toISOString();

      // Silent automatic compliance checks
      const blockReasons = [];
      const certCheck = this.checkCertValidity(lot.certVigencia);
      if (!certCheck.valid) blockReasons.push(`Certificación ${lot.certificacion} vencida (${lot.certVigencia})`);
      if (ppm > 100) blockReasons.push(`Metabisulfito ${ppm} ppm excede límite máximo permitido (100 ppm)`);
      if (tempC > 4.5) blockReasons.push(`Temperatura ${tempC} °C excede límite de cadena de frío (4.5 °C)`);

      if (dictamen === 'APROBADO' && blockReasons.length > 0) {
        dictamen = 'RECHAZADO';
      }

      if (dictamen === 'RECHAZADO') {
        const reason = blockReasons.length
          ? `Bloqueo automático de calidad/cumplimiento: ${blockReasons.join('; ')}.`
          : (payload.observaciones || 'Rechazado por criterio técnico de Laboratorio.');
        lot.estado = 'RECHAZADO';
        lot.laboratorio = {
          evaluadoEn: now,
          analista: payload.analista.trim(),
          gramajeFinalG: gramaje,
          tallaResultante: payload.tallaResultante,
          metabisulfitoFinalPpm: ppm,
          texturaFirmePct: textura,
          mudaPct: muda,
          colorEscala: payload.colorEscala,
          temperaturaFinalC: tempC,
          pesoPorBinLbs: 0,
          binesGeneradosIds: [],
          dictamen: 'RECHAZADO',
          motivoRechazo: reason,
          observaciones: payload.observaciones || ''
        };
        this.logAudit('LABORATORIO', 'VALIDACION', payload.analista.trim(), lot.lotId, 'RECHAZO_BLOQUEADO', `Lote ${lot.lotId} RECHAZADO y bloqueado automáticamente. ${reason}`);
        await StorageEngine.save(state);
        return { ok: true, lot, rejected: true, autoBlocked: blockReasons.length > 0 ? reason : null, createdBins: [] };
      }

      // APPROVED -> Split into N bins of pesoPorBin lbs and birth unique QR passports!
      if (!pesoPorBin || pesoPorBin <= 0) {
        return { ok: false, error: 'Defina un peso por Bin válido (> 0 lbs) para generar los QRs.' };
      }
      const totalBinsEst = Math.ceil(lot.librasRecibidas / pesoPorBin);
      if (totalBinsEst > 120) {
        return { ok: false, error: `El peso por Bin (${pesoPorBin} lb) generaría ${totalBinsEst} bines. Use un peso por bin estándar (ej. 500–2,000 lbs).` };
      }

      // Pre-verify zero duplicate Bin IDs
      const createdIds = [];
      for (let i = 1; i <= totalBinsEst; i++) {
        const binQr = `BIN-${lot.lotId}-${String(i).padStart(2, '0')}`;
        if (this.isDuplicateId('QR', binQr)) {
          this.logAudit('LABORATORIO', 'VALIDACION', payload.analista.trim(), binQr, 'BLOQUEO_DUPLICADO', `Generación bloqueada: QR de Bin duplicado ${binQr}.`);
          await StorageEngine.save(state);
          return { ok: false, error: `ID duplicado bloqueado: el Bin ${binQr} ya existe.` };
        }
      }

      const op = state.ordenesProduccion.find(o => o.id === lot.opId);
      let remaining = Number(lot.librasRecibidas);
      const createdBins = [];

      lot.estado = 'APROBADO';
      lot.laboratorio = {
        evaluadoEn: now,
        analista: payload.analista.trim(),
        gramajeFinalG: gramaje,
        tallaResultante: payload.tallaResultante,
        metabisulfitoFinalPpm: ppm,
        texturaFirmePct: textura,
        mudaPct: muda,
        colorEscala: payload.colorEscala,
        temperaturaFinalC: tempC,
        pesoPorBinLbs: pesoPorBin,
        binesGeneradosIds: createdIds,
        dictamen: 'APROBADO',
        motivoRechazo: null,
        observaciones: payload.observaciones || 'Parámetros conformes. Liberado para proceso.'
      };

      let idx = 1;
      while (remaining > 0.01) {
        const binWeight = Number(Math.min(pesoPorBin, remaining).toFixed(2));
        remaining = Number((remaining - binWeight).toFixed(2));
        const qrId = `BIN-${lot.lotId}-${String(idx).padStart(2, '0')}`;
        createdIds.push(qrId);

        const evtRecId = `EVT-R-${lot.lotId}-${idx}`;
        const evtLabId = `EVT-L-${lot.lotId}-${idx}`;
        const passport = {
          qrId,
          tipo: 'BIN',
          lotId: lot.lotId,
          opId: lot.opId,
          etapaActual: 'BINES',
          estado: 'APROBADO',
          parentLinks: [],
          origen: {
            lotId: lot.lotId,
            granja: lot.granja,
            codigoINP: lot.codigoINP,
            piscina: lot.piscina,
            sector: lot.sector,
            guiaFicha: lot.guiaFicha,
            placaVehiculo: lot.placaVehiculo,
            certificacion: lot.certificacion,
            certCodigo: lot.certCodigo,
            certVigencia: lot.certVigencia,
            librasRemitidasLote: lot.librasRemitidas,
            librasRecibidasLote: lot.librasRecibidas,
            fechaLlegada: lot.fechaLlegada
          },
          laboratorio: { ...lot.laboratorio, completado: true },
          pesos: {
            brutoLbs: Number((binWeight + 180).toFixed(2)),
            taraLbs: 180,
            netoInicialLbs: binWeight,
            consumidoLbs: 0,
            disponibleLbs: binWeight,
            mermaLbs: 0,
            rendimientoPct: 100
          },
          detalleTecnico: {
            linea: 'Recepción / Pre-cámara',
            presentacion: op ? op.productoTalla : `${payload.tallaResultante}`,
            talla: payload.tallaResultante,
            cajetaLbs: op ? op.presentacionCajetaLbs : 2
          },
          eventos: [
            {
              id: evtRecId, timestamp: lot.fechaLlegada, etapa: 'RECEPCION',
              accion: `Recepción de Pesca Lote ${lot.lotId}`,
              ubicacion: 'Andén Recepción 1',
              operador: lot.operadorRecepcion,
              pesoEntradaLbs: lot.librasRemitidas, pesoSalidaLbs: lot.librasRecibidas, mermaLbs: lot.diferenciaTransporteLbs, temperaturaC: lot.temperaturaC,
              detalles: `${lot.granja} · Piscina ${lot.piscina} (${lot.sector}) · Guía/Ficha ${lot.guiaFicha} · Remitidas ${fmtLbs(lot.librasRemitidas)} lb / Recibidas ${fmtLbs(lot.librasRecibidas)} lb · Cert. ${lot.certificacion} vig. ${lot.certVigencia}`,
              hash: computeHash(`${evtRecId}|${lot.fechaLlegada}|${qrId}|${lot.librasRecibidas}`)
            },
            {
              id: evtLabId, timestamp: now, etapa: 'LABORATORIO',
              accion: `Aprobación Laboratorio y Nacimiento de QR ${qrId}`,
              ubicacion: 'Lab. Control Calidad',
              operador: payload.analista.trim(),
              pesoEntradaLbs: binWeight, pesoSalidaLbs: binWeight, mermaLbs: 0, temperaturaC: tempC,
              detalles: `Lote ${lot.lotId} aprobado -> Bin #${idx} (${fmtLbs(binWeight)} lb) · Gramaje ${gramaje}g (${payload.tallaResultante}) · Metabisulfito ${ppm} ppm · Textura ${textura}% firme · Color ${payload.colorEscala}`,
              hash: computeHash(`${evtLabId}|${now}|${qrId}|${binWeight}|${ppm}`)
            }
          ]
        };
        state.passports[qrId] = passport;
        createdBins.push(passport);
        idx++;
      }

      // Queue Acosux raw material accounting entry
      const acxId = this.nextCode('ACX-DOC-', 'acosux', 4);
      const unitCost = 2.60;
      const totalUsd = Number((lot.librasRecibidas * unitCost).toFixed(2));
      state.acosuxQueue.unshift({
        id: acxId, fecha: now, tipo: 'INGRESO_MP', opId: lot.opId,
        documentoRef: `${lot.lotId} / ${lot.guiaFicha}`, qrIds: [...createdIds],
        libras: lot.librasRecibidas, costoUnitarioUsd: unitCost, montoTotalUsd: totalUsd,
        cuentaDebe: '1.1.03.01 Inventario MP Camarón Entero', cuentaHaber: '2.1.01.04 Proveedores Camaroneros',
        centroCosto: 'CC-REC-01', estado: 'PENDIENTE', comprobanteAcosux: null,
        sincronizadoEn: null, hashIntegridad: computeHash(`${acxId}|${lot.lotId}|${totalUsd}`)
      });

      this.logAudit(
        'LABORATORIO', 'INFO', payload.analista.trim(), lot.lotId, 'APROBACION_Y_BINES',
        `Lote ${lot.lotId} (${fmtLbs(lot.librasRecibidas)} lb) aprobado -> nacieron ${createdBins.length} Bines QR (${createdIds[0]} .. ${createdIds[createdIds.length - 1]}) a ${fmtLbs(pesoPorBin)} lb/bin.`
      );
      await StorageEngine.save(state);
      return { ok: true, lot, rejected: false, createdBins };
    },

    // =======================================================================
    // 3. PROCESO (WIP), TRANSFORMACIÓN Y EMPAQUE EN CAJETAS/MASTERS (2 / 4 LBS)
    // =======================================================================
    async executeTransformationOrPacking(payload) {
      const mode = payload.mode === 'LINEA_WIP' ? 'LINEA_WIP' : 'EMPAQUE_CAJETAS';
      const op = state.ordenesProduccion.find(o => o.id === payload.opId);
      const opShort = (payload.opId || 'OP').replace(/[^0-9]/g, '').slice(-5) || '26000';

      const customQr = (payload.qrId || '').trim().toUpperCase();
      const qrId = customQr || (mode === 'LINEA_WIP'
        ? this.nextCode('QR-PRC-2026-', 'proceso', 4)
        : this.nextCode(`CAJ-${opShort}-`, 'cajeta', 2));

      if (this.isDuplicateId('QR', qrId)) {
        this.logAudit('PROCESO', 'VALIDACION', state.meta.operadorActivo, qrId, 'BLOQUEO_DUPLICADO', `Intento bloqueado de generar QR duplicado: ${qrId}.`);
        await StorageEngine.save(state);
        return { ok: false, error: `ID duplicado bloqueado: el pasaporte ${qrId} ya existe.` };
      }

      const allocations = (payload.allocations || []).filter(a => Number(a.lbs) > 0);
      if (!allocations.length) {
        return { ok: false, error: 'Seleccione al menos un Bin o Lote aprobado con libras a consumir.' };
      }

      // Strict cumulative balance validation across ALL selected sources (anti-overconsumption)
      let totalInputLbs = 0;
      const seenParents = new Set();
      for (const a of allocations) {
        if (seenParents.has(a.qrId)) return { ok: false, error: `Fuente duplicada en la operación: ${a.qrId}.` };
        seenParents.add(a.qrId);
        const check = this.canEnterExportLine(a.qrId);
        if (!check.ok) {
          this.logAudit('PROCESO', 'VALIDACION', state.meta.operadorActivo, a.qrId, 'BLOQUEO_ORIGEN', check.reason);
          await StorageEngine.save(state);
          return { ok: false, error: check.reason };
        }
        const src = state.passports[a.qrId];
        const reqLbs = Number(a.lbs);
        if (reqLbs > src.pesos.disponibleLbs + 0.0001) {
          const msg = `Sobreconsumo bloqueado en ${a.qrId}: solicitó ${fmtLbs(reqLbs)} lb pero el saldo disponible es ${fmtLbs(src.pesos.disponibleLbs)} lb.`;
          this.logAudit('PROCESO', 'VALIDACION', state.meta.operadorActivo, a.qrId, 'BLOQUEO_SOBRECONSUMO', msg);
          await StorageEngine.save(state);
          return { ok: false, error: msg };
        }
        totalInputLbs += reqLbs;
      }

      const outputLbs = Number(payload.outputLbs);
      if (!outputLbs || outputLbs <= 0) return { ok: false, error: 'Las libras procesadas / netas de salida deben ser mayores a 0.' };
      if (outputLbs > totalInputLbs + 0.0001) {
        const msg = `Balance de masa inválido: la salida (${fmtLbs(outputLbs)} lb) no puede superar las libras consumidas (${fmtLbs(totalInputLbs)} lb).`;
        this.logAudit('PROCESO', 'VALIDACION', state.meta.operadorActivo, qrId, 'BLOQUEO_MERMA', msg);
        await StorageEngine.save(state);
        return { ok: false, error: msg };
      }

      const mermaLbs = Number((totalInputLbs - outputLbs).toFixed(2));
      const rendimientoPct = Number(((outputLbs / totalInputLbs) * 100).toFixed(1));
      const cajetaLbs = Number(payload.cajetaLbs) === 4 ? 4 : 2;
      const cajetasExactas = Math.floor(outputLbs / cajetaLbs);
      const sobranteLbs = Number((outputLbs - cajetasExactas * cajetaLbs).toFixed(2));
      if (mode === 'EMPAQUE_CAJETAS' && cajetasExactas < 1) {
        return { ok: false, error: `Las libras procesadas (${fmtLbs(outputLbs)} lb) no alcanzan para formar al menos 1 cajeta de ${cajetaLbs} lbs.` };
      }

      const now = payload.fechaEmpaque ? new Date(payload.fechaEmpaque).toISOString() : new Date().toISOString();
      const operario = (payload.operario || state.meta.operadorActivo).trim();
      const linea = payload.linea || 'Entero';
      const talla = payload.talla || (op ? op.tallaObjetivo : '30/40');

      // Deduct exact balances from each predecessor Bin/Lot
      const parentLinks = [];
      for (const a of allocations) {
        const src = state.passports[a.qrId];
        const reqLbs = Number(Number(a.lbs).toFixed(2));
        src.pesos.consumidoLbs = Number((src.pesos.consumidoLbs + reqLbs).toFixed(2));
        src.pesos.disponibleLbs = Number(Math.max(0, src.pesos.netoInicialLbs - src.pesos.consumidoLbs).toFixed(2));
        if (src.pesos.disponibleLbs <= 0.01) { src.pesos.disponibleLbs = 0; src.estado = 'AGOTADO'; }
        parentLinks.push({ qrId: a.qrId, lbsConsumidas: reqLbs });
      }

      const summaryLinks = parentLinks.map(l => `${l.qrId} (${fmtLbs(l.lbsConsumidas)} lb)`).join(' + ');
      const evtId = 'EVT-' + Date.now().toString().slice(-6);

      if (mode === 'LINEA_WIP') {
        const passport = {
          qrId,
          tipo: 'LOTE_PROCESO',
          opId: payload.opId,
          etapaActual: 'PROCESO',
          estado: 'EN_PROCESO',
          parentLinks,
          origen: null, laboratorio: null,
          pesos: {
            brutoLbs: totalInputLbs, taraLbs: 0, netoInicialLbs: outputLbs,
            consumidoLbs: 0, disponibleLbs: outputLbs, mermaLbs, rendimientoPct
          },
          detalleTecnico: {
            linea,
            presentacion: `${linea} ${talla}`,
            talla,
            operacion: `Línea ${linea}`,
            cajetaLbs,
            operario
          },
          eventos: [{
            id: evtId, timestamp: now, etapa: 'PROCESO',
            accion: `Transformación Línea ${linea}${parentLinks.length > 1 ? ` (${parentLinks.length} fuentes)` : ''}`,
            ubicacion: `Línea ${linea}`,
            operador: operario,
            pesoEntradaLbs: totalInputLbs, pesoSalidaLbs: outputLbs, mermaLbs, temperaturaC: Number(payload.temperaturaC || 3.0),
            detalles: `Consumo: ${summaryLinks} · Línea ${linea} · Talla ${talla} · Salida ${fmtLbs(outputLbs)} lb · Rendimiento ${rendimientoPct}% · Merma ${fmtLbs(mermaLbs)} lb`,
            hash: computeHash(`${evtId}|${now}|PROCESO|${qrId}|${outputLbs}`)
          }]
        };
        state.passports[qrId] = passport;

        // Acosux WIP voucher
        const acxId = this.nextCode('ACX-DOC-', 'acosux', 4);
        const unitCost = linea === 'Entero' ? 2.75 : 3.55;
        const totalUsd = Number((outputLbs * unitCost).toFixed(2));
        state.acosuxQueue.unshift({
          id: acxId, fecha: now, tipo: 'CONSUMO_PROCESO', opId: payload.opId,
          documentoRef: qrId, qrIds: [qrId],
          libras: outputLbs, costoUnitarioUsd: unitCost, montoTotalUsd: totalUsd,
          cuentaDebe: '1.1.03.02 Producto en Proceso (WIP)', cuentaHaber: '1.1.03.01 Inventario MP Camarón Entero',
          centroCosto: `CC-PRD-${linea.toUpperCase().slice(0, 4)}`, estado: 'PENDIENTE',
          comprobanteAcosux: null, sincronizadoEn: null,
          hashIntegridad: computeHash(`${acxId}|${qrId}|${totalUsd}`)
        });

        this.logAudit('PROCESO', 'INFO', operario, qrId, 'TRANSFORMACION_WIP', `Lote WIP ${qrId} (${linea} ${talla}): ${fmtLbs(totalInputLbs)} lb -> ${fmtLbs(outputLbs)} lb (${rendimientoPct}%, merma ${fmtLbs(mermaLbs)} lb). Fuentes: ${summaryLinks}.`);
        await StorageEngine.save(state);
        return { ok: true, passport, mode };
      }

      // MODE: EMPAQUE_CAJETAS (Finished Product QR with Inherited History + Exact Box Count!)
      const metodo = payload.metodoCongelacion === 'SALMUERA' ? 'SALMUERA' : 'TUNEL';
      const equipo = payload.equipoCongelacion || (metodo === 'SALMUERA' ? 'Salmuera Continua #1' : 'Túnel Aire Forzado #1');
      const tempC = Number(payload.temperaturaC || (metodo === 'SALMUERA' ? -15.0 : -29.0));
      const glaseoPct = Number(payload.glaseoPct ?? 10);
      const mastersEquiv = Math.max(1, Math.ceil(cajetasExactas / 10));

      const passport = {
        qrId,
        tipo: 'CAJETA',
        opId: payload.opId,
        etapaActual: 'CONGELACION',
        estado: 'CONGELANDO',
        parentLinks,
        origen: null, laboratorio: null,
        pesos: {
          brutoLbs: totalInputLbs, taraLbs: 0, netoInicialLbs: outputLbs,
          consumidoLbs: 0, disponibleLbs: outputLbs, mermaLbs, rendimientoPct
        },
        detalleTecnico: {
          linea,
          presentacion: `${linea} ${talla} · Caja ${cajetaLbs} lbs`,
          talla,
          cajetaLbs,
          cajetasCantidad: cajetasExactas,
          sobranteLbs,
          mastersEquivalentes: mastersEquiv,
          metodoCongelacion: metodo,
          equipoCongelacion: equipo,
          glaseoPct,
          operario,
          fechaEmpaque: now
        },
        eventos: [{
          id: evtId, timestamp: now, etapa: 'CONGELACION',
          accion: `Transformación ${linea} y Empaque (${fmtInt(cajetasExactas)} cajas de ${cajetaLbs} lbs)`,
          ubicacion: equipo,
          operador: operario,
          pesoEntradaLbs: totalInputLbs, pesoSalidaLbs: outputLbs, mermaLbs, temperaturaC: tempC,
          detalles: `Hereda trazabilidad de: ${summaryLinks} · OP ${payload.opId} · Línea ${linea} · Talla ${talla} · ${fmtLbs(outputLbs)} lb netas = ${fmtInt(cajetasExactas)} cajetas de ${cajetaLbs} lbs (${fmtInt(mastersEquiv)} Masters)${sobranteLbs > 0 ? ` · Remanente ${fmtLbs(sobranteLbs)} lb` : ''} · Rendimiento ${rendimientoPct}% (Merma ${fmtLbs(mermaLbs)} lb) · Glaseo ${glaseoPct}% · Ingreso a ${equipo}`,
          hash: computeHash(`${evtId}|${now}|EMPAQUE|${qrId}|${outputLbs}|${cajetasExactas}`)
        }]
      };
      state.passports[qrId] = passport;

      // Acosux Process/Packing voucher
      const acxId = this.nextCode('ACX-DOC-', 'acosux', 4);
      const unitCost = linea === 'Entero' ? 3.15 : linea === 'IQF' ? 4.25 : 3.75;
      const totalUsd = Number((outputLbs * unitCost).toFixed(2));
      state.acosuxQueue.unshift({
        id: acxId, fecha: now, tipo: 'CONSUMO_PROCESO', opId: payload.opId,
        documentoRef: qrId, qrIds: [qrId],
        libras: outputLbs, costoUnitarioUsd: unitCost, montoTotalUsd: totalUsd,
        cuentaDebe: '1.1.03.02 Producto en Proceso (WIP)', cuentaHaber: '1.1.03.01 Inventario MP Camarón Entero',
        centroCosto: `CC-EMP-${linea.toUpperCase().slice(0, 4)}`, estado: 'PENDIENTE',
        comprobanteAcosux: null, sincronizadoEn: null,
        hashIntegridad: computeHash(`${acxId}|${qrId}|${totalUsd}`)
      });

      this.logAudit(
        'EMPAQUE', 'INFO', operario, qrId, 'EMPAQUE_CAJETAS',
        `${fmtInt(cajetasExactas)} cajetas de ${cajetaLbs} lbs (${fmtLbs(outputLbs)} lb · Línea ${linea} ${talla}) generadas desde ${parentLinks.length} fuente(s) -> ${equipo}.`
      );
      await StorageEngine.save(state);
      return { ok: true, passport, mode };
    },

    // =======================================================================
    // 4. REPROCESO CON MERMA EXACTA Y HERENCIA
    // =======================================================================
    async createReworkLot(payload) {
      const src = state.passports[payload.sourceQrId];
      if (!src) return { ok: false, error: 'Lote previo de origen no encontrado.' };
      const inputLbs = Number(payload.inputLbs);
      const outputLbs = Number(payload.outputLbs);
      if (!inputLbs || inputLbs <= 0) return { ok: false, error: 'Las libras a reprocesar deben ser mayores a 0.' };
      if (inputLbs > src.pesos.disponibleLbs + 0.0001) {
        const msg = `Sobreconsumo bloqueado en ${src.qrId}: saldo disponible ${fmtLbs(src.pesos.disponibleLbs)} lb, solicitado ${fmtLbs(inputLbs)} lb.`;
        this.logAudit('REPROCESO', 'VALIDACION', state.meta.operadorActivo, src.qrId, 'BLOQUEO_SOBRECONSUMO', msg);
        await StorageEngine.save(state);
        return { ok: false, error: msg };
      }
      if (!outputLbs || outputLbs <= 0 || outputLbs > inputLbs + 0.0001) {
        return { ok: false, error: 'Las libras recuperadas deben ser mayores a 0 y no pueden superar las libras ingresadas a reproceso.' };
      }

      const qrId = this.nextCode('QR-REP-2026-', 'reproceso', 4);
      const mermaLbs = Number((inputLbs - outputLbs).toFixed(2));
      const rendimientoPct = Number(((outputLbs / inputLbs) * 100).toFixed(1));
      const now = new Date().toISOString();
      const operario = (payload.operario || state.meta.operadorActivo).trim();

      src.pesos.consumidoLbs = Number((src.pesos.consumidoLbs + inputLbs).toFixed(2));
      src.pesos.disponibleLbs = Number(Math.max(0, src.pesos.netoInicialLbs - src.pesos.consumidoLbs).toFixed(2));
      if (src.pesos.disponibleLbs <= 0.01) { src.pesos.disponibleLbs = 0; src.estado = 'AGOTADO'; }

      const evtId = 'EVT-' + Date.now().toString().slice(-6);
      const passport = {
        qrId,
        tipo: 'REPROCESO',
        opId: src.opId,
        etapaActual: 'REPROCESO',
        estado: 'EN_PROCESO',
        parentLinks: [{ qrId: src.qrId, lbsConsumidas: inputLbs }],
        origen: null, laboratorio: null,
        pesos: {
          brutoLbs: inputLbs, taraLbs: 0, netoInicialLbs: outputLbs,
          consumidoLbs: 0, disponibleLbs: outputLbs, mermaLbs, rendimientoPct
        },
        detalleTecnico: {
          linea: payload.lineaDestino || src.detalleTecnico.linea || 'Cola',
          presentacion: `${payload.lineaDestino || src.detalleTecnico.linea || 'Cola'} ${payload.nuevaTalla || src.detalleTecnico.talla}`,
          talla: payload.nuevaTalla || src.detalleTecnico.talla,
          motivoReproceso: payload.motivo,
          cajetaLbs: src.detalleTecnico.cajetaLbs || 2,
          operario
        },
        eventos: [{
          id: evtId, timestamp: now, etapa: 'REPROCESO',
          accion: 'Reproceso y Recuperación de Lote',
          ubicacion: 'Mesa Reproceso #1',
          operador: operario,
          pesoEntradaLbs: inputLbs, pesoSalidaLbs: outputLbs, mermaLbs, temperaturaC: Number(payload.temperaturaC || 2.8),
          detalles: `Origen ${src.qrId} (${fmtLbs(inputLbs)} lb) · Recuperado ${fmtLbs(outputLbs)} lb (${rendimientoPct}%) · Merma exacta ${fmtLbs(mermaLbs)} lb (${(100 - rendimientoPct).toFixed(1)}%) · Motivo: ${payload.motivo}`,
          hash: computeHash(`${evtId}|${now}|REPROCESO|${qrId}|${outputLbs}|${mermaLbs}`)
        }]
      };
      state.passports[qrId] = passport;
      this.logAudit('REPROCESO', 'INFO', operario, qrId, 'REGISTRO_REPROCESO', `Reproceso desde ${src.qrId}: ${fmtLbs(inputLbs)} lb -> ${fmtLbs(outputLbs)} lb recuperadas (${rendimientoPct}%), merma exacta ${fmtLbs(mermaLbs)} lb. Motivo: ${payload.motivo}.`);
      await StorageEngine.save(state);
      return { ok: true, passport };
    },

    // =======================================================================
    // 5. CONGELACIÓN -> CÁMARA DE FRÍO -> CONTENEDOR -> ACOSUX
    // =======================================================================
    async transferToColdRoom(qrId, camara, ubicacionRack, tempNucleoC, operador) {
      const p = state.passports[qrId];
      if (!p || p.tipo !== 'CAJETA' || p.etapaActual !== 'CONGELACION') {
        return { ok: false, error: 'Solo lotes en Congelación pueden transferirse a Cámara de Frío.' };
      }
      const temp = Number(tempNucleoC);
      if (temp > -16) {
        const msg = `Temperatura de núcleo insuficiente (${temp} °C): requiere <= -16.0 °C para ingreso a Cámara de Frío.`;
        this.logAudit('CAMARA_FRIO', 'VALIDACION', operador || state.meta.operadorActivo, qrId, 'BLOQUEO_TEMPERATURA', msg);
        await StorageEngine.save(state);
        return { ok: false, error: msg };
      }
      const now = new Date().toISOString();
      p.etapaActual = 'CAMARA_FRIO';
      p.estado = 'ALMACENADO';
      p.detalleTecnico.camara = camara;
      p.detalleTecnico.ubicacionRack = ubicacionRack.trim().toUpperCase();

      const evtId = 'EVT-' + Date.now().toString().slice(-6);
      p.eventos.push({
        id: evtId, timestamp: now, etapa: 'CAMARA_FRIO',
        accion: 'Congelación Completada — Ingreso a Cámara de Frío',
        ubicacion: `${camara} · Rack ${p.detalleTecnico.ubicacionRack}`,
        operador: operador || state.meta.operadorActivo,
        pesoEntradaLbs: p.pesos.netoInicialLbs, pesoSalidaLbs: p.pesos.netoInicialLbs, mermaLbs: 0, temperaturaC: temp,
        detalles: `Ciclo ${p.detalleTecnico.metodoCongelacion} (${p.detalleTecnico.equipoCongelacion}) finalizado con ${temp} °C al núcleo. ${fmtInt(p.detalleTecnico.cajetasCantidad)} cajas de ${p.detalleTecnico.cajetaLbs} lbs estibadas en ${camara} (${p.detalleTecnico.ubicacionRack}).`,
        hash: computeHash(`${evtId}|${now}|CAMARA_FRIO|${qrId}|${temp}`)
      });

      const acxId = this.nextCode('ACX-DOC-', 'acosux', 4);
      const unitCost = p.detalleTecnico.linea === 'Entero' ? 3.35 : p.detalleTecnico.linea === 'IQF' ? 4.45 : 3.95;
      const totalUsd = Number((p.pesos.netoInicialLbs * unitCost).toFixed(2));
      state.acosuxQueue.unshift({
        id: acxId, fecha: now, tipo: 'INGRESO_PT', opId: p.opId,
        documentoRef: qrId, qrIds: [qrId],
        libras: p.pesos.netoInicialLbs, costoUnitarioUsd: unitCost, montoTotalUsd: totalUsd,
        cuentaDebe: '1.1.03.04 Producto Terminado Cámara Frío', cuentaHaber: '1.1.03.02 Producto en Proceso (WIP)',
        centroCosto: camara.includes('1') ? 'CC-FRIO-C1' : 'CC-FRIO-C2',
        estado: 'PENDIENTE', comprobanteAcosux: null, sincronizadoEn: null,
        hashIntegridad: computeHash(`${acxId}|${qrId}|${totalUsd}`)
      });

      this.logAudit('CAMARA_FRIO', 'INFO', operador || state.meta.operadorActivo, qrId, 'INGRESO_CAMARA', `${qrId} (${fmtLbs(p.pesos.netoInicialLbs)} lb / ${fmtInt(p.detalleTecnico.cajetasCantidad)} cajas) almacenado en ${camara}, Rack ${p.detalleTecnico.ubicacionRack} (${temp} °C).`);
      await StorageEngine.save(state);
      return { ok: true, passport: p };
    },

    async createOrLoadContainer(payload) {
      const contenedorNum = (payload.contenedorNum || '').trim().toUpperCase();
      if (!contenedorNum) return { ok: false, error: 'El número de Contenedor Reefer es obligatorio.' };
      const selectedCajetas = (payload.cajetaQrIds || []).filter(Boolean);
      if (!selectedCajetas.length) return { ok: false, error: 'Seleccione al menos un lote de Cajetas/Masters de Cámara de Frío.' };

      const existingContainer = payload.existingContainerQrId ? state.passports[payload.existingContainerQrId] : null;
      if (!existingContainer && this.isDuplicateId('CONTENEDOR', contenedorNum)) {
        this.logAudit('EMBARQUES', 'VALIDACION', state.meta.operadorActivo, contenedorNum, 'BLOQUEO_DUPLICADO', `Intento bloqueado de duplicar Contenedor Reefer: ${contenedorNum}.`);
        await StorageEngine.save(state);
        return { ok: false, error: `ID duplicado bloqueado: el contenedor ${contenedorNum} ya existe.` };
      }

      let addedLbs = 0;
      for (const cid of selectedCajetas) {
        const c = state.passports[cid];
        if (!c || c.tipo !== 'CAJETA' || c.etapaActual !== 'CAMARA_FRIO' || c.pesos.disponibleLbs <= 0) {
          const msg = `Sobreconsumo/Estado bloqueado: ${cid} no tiene saldo disponible en Cámara de Frío.`;
          this.logAudit('EMBARQUES', 'VALIDACION', state.meta.operadorActivo, cid, 'BLOQUEO_EMBARQUE', msg);
          await StorageEngine.save(state);
          return { ok: false, error: msg };
        }
        const check = this.canEnterExportLine(cid);
        if (!check.ok) {
          this.logAudit('EMBARQUES', 'VALIDACION', state.meta.operadorActivo, cid, 'BLOQUEO_CERTIFICACION', check.reason);
          await StorageEngine.save(state);
          return { ok: false, error: check.reason };
        }
        addedLbs += c.pesos.disponibleLbs;
      }

      const now = new Date().toISOString();
      let cnt = existingContainer;
      if (!cnt) {
        const qrId = this.nextCode('QR-CNT-2026-', 'contenedor', 4);
        const firstCaj = state.passports[selectedCajetas[0]];
        cnt = {
          qrId, tipo: 'CONTENEDOR', opId: payload.opId || firstCaj.opId, etapaActual: 'CONTENEDOR', estado: 'EN_CARGA',
          parentLinks: [], origen: null, laboratorio: null,
          pesos: { brutoLbs: 0, taraLbs: 0, netoInicialLbs: 0, consumidoLbs: 0, disponibleLbs: 0, mermaLbs: 0, rendimientoPct: 100 },
          detalleTecnico: {
            presentacion: firstCaj.detalleTecnico.presentacion, talla: firstCaj.detalleTecnico.talla,
            contenedorNum, selloNaviero: payload.selloNaviero.trim().toUpperCase(),
            naviera: payload.naviera.trim(), puertoDestino: payload.puertoDestino.trim(),
            booking: payload.booking.trim().toUpperCase(), tempSetpointC: Number(payload.tempSetpointC || -20)
          },
          eventos: []
        };
        state.passports[qrId] = cnt;
      }

      const loadedLabels = [];
      for (const cid of selectedCajetas) {
        const c = state.passports[cid];
        const lbs = c.pesos.disponibleLbs;
        c.pesos.consumidoLbs = c.pesos.netoInicialLbs;
        c.pesos.disponibleLbs = 0;
        c.etapaActual = 'CONTENEDOR';
        c.estado = 'EMBARCADO';
        c.detalleTecnico.contenedorNum = cnt.detalleTecnico.contenedorNum;

        const evC = 'EVT-' + Date.now().toString().slice(-6) + Math.floor(Math.random() * 90);
        c.eventos.push({
          id: evC, timestamp: now, etapa: 'CONTENEDOR',
          accion: `Estiba en Contenedor Reefer ${cnt.detalleTecnico.contenedorNum}`,
          ubicacion: 'Andén Embarque 1', operador: payload.operador || state.meta.operadorActivo,
          pesoEntradaLbs: lbs, pesoSalidaLbs: lbs, mermaLbs: 0, temperaturaC: cnt.detalleTecnico.tempSetpointC,
          detalles: `Cargado en ${cnt.qrId} (${cnt.detalleTecnico.contenedorNum}) destino ${cnt.detalleTecnico.puertoDestino}.`,
          hash: computeHash(`${evC}|${now}|CONTENEDOR|${cid}|${cnt.qrId}`)
        });
        cnt.parentLinks.push({ qrId: cid, lbsConsumidas: lbs });
        loadedLabels.push(`${cid} (${fmtLbs(lbs)} lb)`);
      }

      cnt.pesos.brutoLbs = Number((cnt.pesos.brutoLbs + addedLbs).toFixed(2));
      cnt.pesos.netoInicialLbs = Number((cnt.pesos.netoInicialLbs + addedLbs).toFixed(2));
      cnt.pesos.disponibleLbs = cnt.pesos.netoInicialLbs;

      const evtCnt = 'EVT-' + Date.now().toString().slice(-6);
      cnt.eventos.push({
        id: evtCnt, timestamp: now, etapa: 'CONTENEDOR',
        accion: existingContainer ? 'Adición de Carga en Contenedor' : 'Apertura y Estiba de Contenedor Reefer',
        ubicacion: 'Andén Embarque 1', operador: payload.operador || state.meta.operadorActivo,
        pesoEntradaLbs: addedLbs, pesoSalidaLbs: cnt.pesos.netoInicialLbs, mermaLbs: 0, temperaturaC: cnt.detalleTecnico.tempSetpointC,
        detalles: `Contenedor ${cnt.detalleTecnico.contenedorNum} · Sello ${cnt.detalleTecnico.selloNaviero} · Estibado: ${loadedLabels.join(', ')}`,
        hash: computeHash(`${evtCnt}|${now}|LOAD|${cnt.qrId}|${cnt.pesos.netoInicialLbs}`)
      });

      this.logAudit('EMBARQUES', 'INFO', payload.operador || state.meta.operadorActivo, cnt.qrId, 'ESTIBA_CONTENEDOR', `Estiba de ${fmtLbs(addedLbs)} lb en ${cnt.detalleTecnico.contenedorNum} (${loadedLabels.join(', ')}).`);
      await StorageEngine.save(state);
      return { ok: true, passport: cnt };
    },

    // Open an empty Reefer Container ready to receive scanned Cajetas/Masters from Cold Room
    async createContainerShell(payload) {
      const contenedorNum = (payload.contenedorNum || '').trim().toUpperCase();
      if (!contenedorNum) return { ok: false, error: 'El N.º de Contenedor Reefer es obligatorio.' };
      if (this.isDuplicateId('CONTENEDOR', contenedorNum)) {
        this.logAudit('EMBARQUES', 'VALIDACION', state.meta.operadorActivo, contenedorNum, 'BLOQUEO_DUPLICADO', `Intento bloqueado de abrir contenedor duplicado: ${contenedorNum}.`);
        await StorageEngine.save(state);
        return { ok: false, error: `ID duplicado bloqueado: el contenedor ${contenedorNum} ya está registrado.` };
      }
      const op = state.ordenesProduccion.find(o => o.id === payload.opId);
      const qrId = this.nextCode('QR-CNT-2026-', 'contenedor', 4);
      const now = new Date().toISOString();
      const cnt = {
        qrId, tipo: 'CONTENEDOR', opId: payload.opId || (op ? op.id : 'OP-2026-201'),
        etapaActual: 'CONTENEDOR', estado: 'EN_CARGA',
        parentLinks: [], origen: null, laboratorio: null,
        pesos: { brutoLbs: 0, taraLbs: 0, netoInicialLbs: 0, consumidoLbs: 0, disponibleLbs: 0, mermaLbs: 0, rendimientoPct: 100 },
        detalleTecnico: {
          presentacion: op ? `${op.productoTalla} · Caja ${op.presentacionCajetaLbs} lbs` : 'Exportación',
          talla: op ? op.tallaObjetivo : '30/40',
          contenedorNum,
          selloNaviero: (payload.selloNaviero || '').trim().toUpperCase(),
          selloAduana: (payload.selloAduana || '').trim().toUpperCase(),
          naviera: (payload.naviera || '').trim(),
          puertoDestino: (payload.puertoDestino || (op ? op.destino : '')).trim(),
          booking: (payload.booking || '').trim().toUpperCase(),
          tempSetpointC: Number(payload.tempSetpointC || -20)
        },
        eventos: [{
          id: 'EVT-' + Date.now().toString().slice(-6), timestamp: now, etapa: 'CONTENEDOR',
          accion: 'Apertura de Contenedor Reefer para Embarque',
          ubicacion: 'Andén Embarque 1', operador: payload.operador || state.meta.operadorActivo,
          pesoEntradaLbs: 0, pesoSalidaLbs: 0, mermaLbs: 0, temperaturaC: Number(payload.tempSetpointC || -20),
          detalles: `Contenedor ${contenedorNum} · Naviera ${payload.naviera} · Sello Nav. ${payload.selloNaviero}${payload.selloAduana ? ' · Sello Aduana ' + payload.selloAduana : ''} · Destino ${payload.puertoDestino || op?.destino || 'Exportación'} · Listo para escaneo de salida de cámara.`,
          hash: computeHash(`OPEN|${now}|${qrId}|${contenedorNum}`)
        }]
      };
      state.passports[qrId] = cnt;
      this.logAudit('EMBARQUES', 'INFO', payload.operador || state.meta.operadorActivo, qrId, 'APERTURA_CONTENEDOR', `Contenedor ${contenedorNum} (${qrId}) abierto para ${cnt.opId} · Naviera ${cnt.detalleTecnico.naviera} · Sello ${cnt.detalleTecnico.selloNaviero}.`);
      await StorageEngine.save(state);
      return { ok: true, passport: cnt };
    },

    async dispatchContainer(qrId, markOpReadyForAcosux = true) {
      const cnt = state.passports[qrId];
      if (!cnt || cnt.tipo !== 'CONTENEDOR') return { ok: false, error: 'Contenedor no encontrado.' };
      if (cnt.estado === 'DESPACHADO') return { ok: false, error: 'Este contenedor ya fue despachado.' };
      if (!cnt.parentLinks || cnt.parentLinks.length === 0 || cnt.pesos.netoInicialLbs <= 0) {
        return { ok: false, error: 'No se puede cerrar un contenedor vacío. Escanee al menos un lote de cajetas desde Cámara de Frío.' };
      }

      const now = new Date().toISOString();
      cnt.etapaActual = 'DESPACHADO';
      cnt.estado = 'DESPACHADO';
      const evtId = 'EVT-' + Date.now().toString().slice(-6);
      cnt.eventos.push({
        id: evtId, timestamp: now, etapa: 'DESPACHADO',
        accion: 'Cierre de Sellos y Despacho Final a Puerto',
        ubicacion: `Salida Planta -> ${cnt.detalleTecnico.puertoDestino}`,
        operador: state.meta.operadorActivo,
        pesoEntradaLbs: cnt.pesos.netoInicialLbs, pesoSalidaLbs: cnt.pesos.netoInicialLbs, mermaLbs: 0, temperaturaC: cnt.detalleTecnico.tempSetpointC,
        detalles: `Contenedor ${cnt.detalleTecnico.contenedorNum} precintado (Sello ${cnt.detalleTecnico.selloNaviero}${cnt.detalleTecnico.selloAduana ? ' / ' + cnt.detalleTecnico.selloAduana : ''}). Ciclo físico cerrado.`,
        hash: computeHash(`${evtId}|${now}|DISPATCH|${qrId}|${cnt.pesos.netoInicialLbs}`)
      });

      // Also close physical lifecycle on every loaded Cajeta/Master inside this container
      const touchedOpIds = new Set([cnt.opId]);
      for (const link of cnt.parentLinks) {
        const caj = state.passports[link.qrId];
        if (caj) {
          touchedOpIds.add(caj.opId);
          caj.etapaActual = 'DESPACHADO';
          caj.estado = 'DESPACHADO';
          const evClose = 'EVT-C' + Date.now().toString().slice(-5) + Math.floor(Math.random() * 90);
          caj.eventos.push({
            id: evClose, timestamp: now, etapa: 'DESPACHADO',
            accion: `Cierre de Ciclo Físico — Contenedor ${cnt.detalleTecnico.contenedorNum} Despachado`,
            ubicacion: `Puerto / Tránsito -> ${cnt.detalleTecnico.puertoDestino}`,
            operador: state.meta.operadorActivo,
            pesoEntradaLbs: caj.pesos.netoInicialLbs, pesoSalidaLbs: caj.pesos.netoInicialLbs, mermaLbs: 0, temperaturaC: cnt.detalleTecnico.tempSetpointC,
            detalles: `Sello Naviero ${cnt.detalleTecnico.selloNaviero} aplicado · ${cnt.detalleTecnico.naviera} · Listo para facturación y cierre contable en Acosux.`,
            hash: computeHash(`${evClose}|${now}|${caj.qrId}|${cnt.qrId}`)
          });
        }
      }

      // Update linked OP(s) -> "Embarcada - Lista para Acosux"
      const markedOps = [];
      for (const oid of touchedOpIds) {
        const op = state.ordenesProduccion.find(o => o.id === oid);
        if (!op) continue;
        const opShippedLbs = Object.values(state.passports)
          .filter(p => p.tipo === 'CAJETA' && p.opId === oid && (p.estado === 'EMBARCADO' || p.estado === 'DESPACHADO'))
          .reduce((s, p) => s + p.pesos.netoInicialLbs, 0);
        if (markOpReadyForAcosux || opShippedLbs >= op.librasMeta) {
          op.estado = 'EMBARCADA_ACOSUX';
          op.contenedorDespacho = cnt.detalleTecnico.contenedorNum;
          op.despachadaEn = now;
          markedOps.push(op.id);
        }
      }

      const acxId = this.nextCode('ACX-DOC-', 'acosux', 4);
      const unitCost = 3.85;
      const totalUsd = Number((cnt.pesos.netoInicialLbs * unitCost).toFixed(2));
      state.acosuxQueue.unshift({
        id: acxId, fecha: now, tipo: 'DESPACHO_EXP', opId: cnt.opId,
        documentoRef: `${cnt.detalleTecnico.contenedorNum} (${cnt.opId})`, qrIds: [cnt.qrId, ...cnt.parentLinks.map(l => l.qrId)],
        libras: cnt.pesos.netoInicialLbs, costoUnitarioUsd: unitCost, montoTotalUsd: totalUsd,
        cuentaDebe: '5.1.01.01 Costo de Ventas Exportación Camarón', cuentaHaber: '1.1.03.04 Producto Terminado Cámara Frío',
        centroCosto: 'CC-EXP-01', estado: 'PENDIENTE', comprobanteAcosux: null, sincronizadoEn: null,
        hashIntegridad: computeHash(`${acxId}|${cnt.qrId}|${totalUsd}`)
      });

      this.logAudit('EMBARQUES', 'INFO', state.meta.operadorActivo, qrId, 'DESPACHO_CONTENEDOR', `Contenedor ${cnt.detalleTecnico.contenedorNum} (${fmtLbs(cnt.pesos.netoInicialLbs)} lb) despachado a ${cnt.detalleTecnico.puertoDestino}. OP(s) marcadas como Embarcada - Lista para Acosux: ${markedOps.join(', ') || cnt.opId}.`);
      await StorageEngine.save(state);
      return { ok: true, passport: cnt, markedOps };
    },

    // =======================================================================
    // 5B. PROGRESSIVE STATION QR SCANNER (ESTACIONES 1, 2A, 2B, 3, 4)
    // =======================================================================
    async processStationScan(payload) {
      const raw = String(payload.qrCode || '').trim().toUpperCase();
      if (!raw) return { ok: false, error: 'Ingrese o escanee un código QR válido.' };
      const token = raw.includes('|') ? raw.split('|')[1] : raw;
      const p = state.passports[token] || Object.values(state.passports).find(x =>
        x.qrId.toUpperCase() === token || (x.detalleTecnico?.contenedorNum || '').toUpperCase() === token
      );
      if (!p) return { ok: false, error: `Código QR "${token}" no encontrado en el sistema.` };

      const stationId = payload.stationId || 'EST_1';
      const stMeta = PLANT_STATIONS.find(s => s.id === stationId) || PLANT_STATIONS[0];
      const operario = (payload.operario || state.meta.operadorActivo).trim();
      const notas = (payload.notas || '').trim();
      const temp = Number(payload.temperaturaC);
      const now = new Date().toISOString();

      // Check certification compliance before advancing
      const linCheck = this.resolveFullLineage(p.qrId);
      if (!linCheck.allCertsValid && (stationId === 'EST_1' || stationId === 'EST_4')) {
        const msg = `Bloqueo automático en ${stMeta.code}: ${p.qrId} tiene una certificación vencida.`;
        this.logAudit('TERMINAL', 'VALIDACION', operario, p.qrId, 'BLOQUEO_ESTACION', msg);
        await StorageEngine.save(state);
        return { ok: false, error: msg };
      }

      // ESTACIÓN 4: SALIDA DE CÁMARA / EMBARQUE A CONTENEDOR (BAJA DE INVENTARIO)
      if (stationId === 'EST_4') {
        if (p.tipo !== 'CAJETA') {
          return { ok: false, error: `Estación 4 requiere escanear Cajetas/Masters de Cámara de Frío (${p.qrId} es ${p.tipo}).` };
        }
        if (p.etapaActual !== 'CAMARA_FRIO' || p.pesos.disponibleLbs <= 0) {
          const msg = `Baja de inventario bloqueada: ${p.qrId} no tiene stock disponible en Cámara de Frío (estado actual: ${p.estado}).`;
          this.logAudit('TERMINAL', 'VALIDACION', operario, p.qrId, 'BLOQUEO_SALIDA_CAMARA', msg);
          await StorageEngine.save(state);
          return { ok: false, error: msg };
        }
        let targetContainerQr = payload.containerQrId;
        if (!targetContainerQr) {
          const openCnt = Object.values(state.passports).find(x => x.tipo === 'CONTENEDOR' && x.estado !== 'DESPACHADO');
          if (!openCnt) {
            return { ok: false, error: 'No hay un Contenedor Reefer abierto. Seleccione o abra un contenedor en Estación 4 o en Embarques.' };
          }
          targetContainerQr = openCnt.qrId;
        }
        const loadRes = await this.createOrLoadContainer({
          existingContainerQrId: targetContainerQr,
          contenedorNum: state.passports[targetContainerQr].detalleTecnico.contenedorNum,
          cajetaQrIds: [p.qrId],
          operador: operario
        });
        if (!loadRes.ok) return loadRes;
        return { ok: true, passport: state.passports[p.qrId], container: loadRes.passport, station: stMeta, message: `Baja de inventario ejecutada: ${p.qrId} embarcado en ${loadRes.passport.detalleTecnico.contenedorNum}.` };
      }

      // ESTACIÓN 3: INGRESO A CÁMARA DE FRÍO (EXIGE UBICACIÓN FÍSICA: CÁMARA + RACK/ESTANTE)
      if (stationId === 'EST_3') {
        const camara = (payload.camara || '').trim();
        const estante = (payload.estante || '').trim().toUpperCase();
        if (!camara || !estante) {
          return { ok: false, error: 'Estación 3 exige ubicación física obligatoria: seleccione Cámara y especifique Rack/Estante (ej. Estante B3).' };
        }
        if (Number.isNaN(temp) || temp > -16) {
          const msg = `Bloqueo térmico en Estación 3: ${p.qrId} registra ${temp} °C (requiere <= -16.0 °C para Cámara de Frío).`;
          this.logAudit('TERMINAL', 'VALIDACION', operario, p.qrId, 'BLOQUEO_TEMPERATURA', msg);
          await StorageEngine.save(state);
          return { ok: false, error: msg };
        }
        if (p.tipo === 'CONTENEDOR' || p.estado === 'EMBARCADO' || p.estado === 'DESPACHADO') {
          return { ok: false, error: `${p.qrId} ya se encuentra en etapa ${p.estado} y no puede reingresar a Cámara de Frío.` };
        }
        const wasCold = p.etapaActual === 'CAMARA_FRIO';
        p.etapaActual = 'CAMARA_FRIO';
        p.estado = 'ALMACENADO';
        p.detalleTecnico.camara = camara;
        p.detalleTecnico.ubicacionRack = estante;
        const ubicStr = `${camara} - ${estante}`;
        const evtId = 'EVT-' + Date.now().toString().slice(-6);
        p.eventos.push({
          id: evtId, timestamp: now, etapa: 'CAMARA_FRIO',
          accion: wasCold ? `Estación 3: Reubicación en Cámara de Frío (${ubicStr})` : `Estación 3: Ingreso a Cámara de Frío (${ubicStr})`,
          ubicacion: ubicStr, operador: operario,
          pesoEntradaLbs: p.pesos.disponibleLbs || p.pesos.netoInicialLbs,
          pesoSalidaLbs: p.pesos.disponibleLbs || p.pesos.netoInicialLbs,
          mermaLbs: 0, temperaturaC: temp,
          detalles: `Ubicación física asignada: ${ubicStr} · Temp. núcleo ${temp} °C.${notas ? ' ' + notas : ''}`,
          hash: computeHash(`${evtId}|${now}|EST_3|${p.qrId}|${ubicStr}`)
        });

        // Queue Acosux INGRESO_PT voucher on first Cold Room entry
        const hasPtDoc = state.acosuxQueue.some(d => d.tipo === 'INGRESO_PT' && (d.qrIds || []).includes(p.qrId));
        if (!hasPtDoc && p.tipo === 'CAJETA') {
          const acxId = this.nextCode('ACX-DOC-', 'acosux', 4);
          const unitCost = p.detalleTecnico.linea === 'Entero' ? 3.35 : p.detalleTecnico.linea === 'IQF' ? 4.45 : 3.95;
          const totalUsd = Number((p.pesos.netoInicialLbs * unitCost).toFixed(2));
          state.acosuxQueue.unshift({
            id: acxId, fecha: now, tipo: 'INGRESO_PT', opId: p.opId,
            documentoRef: p.qrId, qrIds: [p.qrId],
            libras: p.pesos.netoInicialLbs, costoUnitarioUsd: unitCost, montoTotalUsd: totalUsd,
            cuentaDebe: '1.1.03.04 Producto Terminado Cámara Frío', cuentaHaber: '1.1.03.02 Producto en Proceso (WIP)',
            centroCosto: camara.includes('1') ? 'CC-FRIO-C1' : camara.includes('2') ? 'CC-FRIO-C2' : 'CC-FRIO-C3',
            estado: 'PENDIENTE', comprobanteAcosux: null, sincronizadoEn: null,
            hashIntegridad: computeHash(`${acxId}|${p.qrId}|${totalUsd}`)
          });
        }

        this.logAudit('TERMINAL', 'INFO', operario, p.qrId, 'ESTACION_3_CAMARA', `${p.qrId} escaneado en Estación 3 -> ${ubicStr} (${temp} °C).`);
        await StorageEngine.save(state);
        return { ok: true, passport: p, station: stMeta, message: `${p.qrId} ingresado a ${ubicStr} (${temp} °C).` };
      }

      // ESTACIÓN 2A (TÚNELES) & ESTACIÓN 2B (MÁQUINA DE SALMUERA)
      if (stationId === 'EST_2A' || stationId === 'EST_2B') {
        if (p.estado === 'EMBARCADO' || p.estado === 'DESPACHADO') {
          return { ok: false, error: `${p.qrId} ya fue embarcado/despachado.` };
        }
        const isSalm = stationId === 'EST_2B';
        const equipo = (payload.equipo || (isSalm ? 'Máquina de Salmuera #1' : 'Túnel Aire Forzado #1')).trim();
        p.etapaActual = 'CONGELACION';
        p.estado = 'CONGELANDO';
        p.detalleTecnico.metodoCongelacion = isSalm ? 'SALMUERA' : 'TUNEL';
        p.detalleTecnico.equipoCongelacion = equipo;
        const evtId = 'EVT-' + Date.now().toString().slice(-6);
        p.eventos.push({
          id: evtId, timestamp: now, etapa: 'CONGELACION',
          accion: `${stMeta.code}: Congelación en ${isSalm ? 'Máquina de Salmuera' : 'Túneles'} (${equipo})`,
          ubicacion: equipo, operador: operario,
          pesoEntradaLbs: p.pesos.disponibleLbs || p.pesos.netoInicialLbs,
          pesoSalidaLbs: p.pesos.disponibleLbs || p.pesos.netoInicialLbs,
          mermaLbs: 0, temperaturaC: Number.isNaN(temp) ? stMeta.defaultTemp : temp,
          detalles: `Registro en ${stMeta.label} · Equipo ${equipo} · Temp. ${Number.isNaN(temp) ? stMeta.defaultTemp : temp} °C.${notas ? ' ' + notas : ''}`,
          hash: computeHash(`${evtId}|${now}|${stationId}|${p.qrId}|${equipo}`)
        });
        this.logAudit('TERMINAL', 'INFO', operario, p.qrId, `ESTACION_${stationId}`, `${p.qrId} registrado en ${equipo} (${isSalm ? 'Salmuera' : 'Túneles'}).`);
        await StorageEngine.save(state);
        return { ok: true, passport: p, station: stMeta, message: `${p.qrId} registrado en ${equipo}.` };
      }

      // ESTACIÓN 1: INGRESO A PROCESO (DESCABEZADO / CLASIFICACIÓN)
      const ubicProc = (payload.ubicacion || 'Línea Descabezado / Clasificación #1').trim();
      if (p.tipo === 'BIN' && p.estado === 'APROBADO') p.detalleTecnico.linea = ubicProc;
      const evtId = 'EVT-' + Date.now().toString().slice(-6);
      p.eventos.push({
        id: evtId, timestamp: now, etapa: 'PROCESO',
        accion: `Estación 1: Ingreso a Proceso (${ubicProc})`,
        ubicacion: ubicProc, operador: operario,
        pesoEntradaLbs: p.pesos.disponibleLbs || p.pesos.netoInicialLbs,
        pesoSalidaLbs: p.pesos.disponibleLbs || p.pesos.netoInicialLbs,
        mermaLbs: 0, temperaturaC: Number.isNaN(temp) ? 3.0 : temp,
        detalles: `Lectura de ingreso a línea de proceso (${ubicProc}) · Temp. ${Number.isNaN(temp) ? 3.0 : temp} °C.${notas ? ' ' + notas : ''}`,
        hash: computeHash(`${evtId}|${now}|EST_1|${p.qrId}|${ubicProc}`)
      });
      this.logAudit('TERMINAL', 'INFO', operario, p.qrId, 'ESTACION_1_PROCESO', `${p.qrId} escaneado en Estación 1 (${ubicProc}).`);
      await StorageEngine.save(state);
      return { ok: true, passport: p, station: stMeta, message: `${p.qrId} registrado en Estación 1 (${ubicProc}).` };
    },

    async appendFieldScanEvent(qrId, accion, temperaturaC, ubicacion, notas) {
      return this.processStationScan({ qrCode: qrId, stationId: 'EST_1', ubicacion, temperaturaC, notas: `${accion || ''} ${notas || ''}`.trim() });
    },

    async syncAcosuxVoucher(docId) {
      const doc = state.acosuxQueue.find(d => d.id === docId);
      if (!doc) return { ok: false, error: 'Comprobante no encontrado.' };
      if (doc.estado === 'SINCRONIZADO') {
        this.logAudit('ACOSUX', 'VALIDACION', state.meta.operadorActivo, docId, 'BLOQUEO_REENVIO', `Reenvío duplicado bloqueado por idempotencia: ${docId} ya fue contabilizado (${doc.comprobanteAcosux}).`);
        await StorageEngine.save(state);
        return { ok: false, error: `Idempotencia: ${docId} ya contabilizado en Acosux (${doc.comprobanteAcosux}).` };
      }
      for (const qid of (doc.qrIds || [])) {
        const lin = this.resolveFullLineage(qid);
        if (lin && !lin.allCertsValid) {
          doc.estado = 'BLOQUEADO';
          this.logAudit('ACOSUX', 'VALIDACION', state.meta.operadorActivo, docId, 'BLOQUEO_CONTABLE', `Envío a Acosux bloqueado: ${qid} contiene certificación vencida.`);
          await StorageEngine.save(state);
          return { ok: false, error: `Envío bloqueado: el pasaporte ${qid} tiene una certificación vencida.` };
        }
      }
      const now = new Date().toISOString();
      const acxNum = 'ACX-2026-' + String(84310 + state.acosuxQueue.filter(x => x.estado === 'SINCRONIZADO').length * 7);
      doc.estado = 'SINCRONIZADO';
      doc.comprobanteAcosux = acxNum;
      doc.sincronizadoEn = now;
      this.logAudit('ACOSUX', 'ACOSUX', state.meta.operadorActivo, docId, 'ENVIO_ACOSUX', `Asiento ${doc.tipo} (${fmtUsd(doc.montoTotalUsd)}) contabilizado en Acosux ERP · ACK ${acxNum}.`);
      await StorageEngine.save(state);
      return { ok: true, doc };
    },

    async syncAllPendingAcosux() {
      const pending = state.acosuxQueue.filter(d => d.estado === 'PENDIENTE');
      let synced = 0, blocked = 0;
      for (const d of pending) {
        const res = await this.syncAcosuxVoucher(d.id);
        if (res.ok) synced++; else blocked++;
      }
      return { synced, blocked };
    },

    // =======================================================================
    // OP MASS-BALANCE RECONCILIATION & ACOSUX INVOICING ENGINE
    // =======================================================================
    computeOPReconciliation(opId) {
      const op = state.ordenesProduccion.find(o => o.id === opId);
      if (!op) return null;
      const allPassports = Object.values(state.passports);
      const opLotsAll = state.receptionLots.filter(l => l.opId === opId);
      const opLotsValid = opLotsAll.filter(l => l.estado !== 'RECHAZADO');
      const opLotsRejected = opLotsAll.filter(l => l.estado === 'RECHAZADO');

      const remitidasLbs = Number(opLotsValid.reduce((s, l) => s + (Number(l.librasRemitidas) || 0), 0).toFixed(2));
      const recibidasLbs = Number(opLotsValid.reduce((s, l) => s + (Number(l.librasRecibidas) || 0), 0).toFixed(2));
      const difTransporteLbs = Number((remitidasLbs - recibidasLbs).toFixed(2));
      const rechazadasLbs = Number(opLotsRejected.reduce((s, l) => s + (Number(l.librasRecibidas) || 0), 0).toFixed(2));
      const pendienteLabLbs = Number(opLotsValid.filter(l => l.estado === 'EN_LABORATORIO').reduce((s, l) => s + (Number(l.librasRecibidas) || 0), 0).toFixed(2));

      const opBins = allPassports.filter(p => p.tipo === 'BIN' && p.opId === opId);
      const binesGeneradosLbs = Number(opBins.reduce((s, p) => s + (p.pesos.netoInicialLbs || 0), 0).toFixed(2));
      const binesDisponiblesLbs = Number(opBins.reduce((s, p) => s + (p.pesos.disponibleLbs || 0), 0).toFixed(2));
      const consumidoDeBinesLbs = Number(opBins.reduce((s, p) => s + (p.pesos.consumidoLbs || 0), 0).toFixed(2));

      const opWip = allPassports.filter(p => (p.tipo === 'LOTE_PROCESO' || p.tipo === 'REPROCESO') && p.opId === opId);
      const wipDisponibleLbs = Number(opWip.reduce((s, p) => s + (p.pesos.disponibleLbs || 0), 0).toFixed(2));
      const reprocesoDisponibleLbs = Number(opWip.filter(p => p.tipo === 'REPROCESO').reduce((s, p) => s + (p.pesos.disponibleLbs || 0), 0).toFixed(2));

      const opCajetas = allPassports.filter(p => p.tipo === 'CAJETA' && p.opId === opId);
      const empacadasLbs = Number(opCajetas.reduce((s, p) => s + (p.pesos.netoInicialLbs || 0), 0).toFixed(2));
      const totalCajas = opCajetas.reduce((s, p) => s + (p.detalleTecnico?.cajetasCantidad || 0), 0);
      const congelandoLbs = Number(opCajetas.filter(p => p.etapaActual === 'CONGELACION').reduce((s, p) => s + (p.pesos.netoInicialLbs || 0), 0).toFixed(2));
      const camaraFrioLbs = Number(opCajetas.filter(p => p.etapaActual === 'CAMARA_FRIO' && p.pesos.disponibleLbs > 0).reduce((s, p) => s + (p.pesos.disponibleLbs || 0), 0).toFixed(2));
      const despachadasContenedorLbs = Number(opCajetas.filter(p => p.etapaActual === 'CONTENEDOR' || p.etapaActual === 'DESPACHADO' || p.estado === 'EMBARCADO' || p.estado === 'DESPACHADO').reduce((s, p) => s + (p.pesos.netoInicialLbs || 0), 0).toFixed(2));

      const mermasProcesoLbs = Number(opWip.reduce((s, p) => s + (p.pesos.mermaLbs || 0), 0).toFixed(2));
      const mermasEmpaqueLbs = Number(opCajetas.reduce((s, p) => s + (p.pesos.mermaLbs || 0), 0).toFixed(2));
      const mermasTotalesLbs = Number((mermasProcesoLbs + mermasEmpaqueLbs).toFixed(2));

      const deltaRecepcionVsBines = Number((recibidasLbs - (pendienteLabLbs + binesDisponiblesLbs + consumidoDeBinesLbs)).toFixed(2));
      const salidaProcesoMasMerma = Number((wipDisponibleLbs + empacadasLbs + mermasTotalesLbs).toFixed(2));
      const deltaProcesoVsSalida = Number((consumidoDeBinesLbs - salidaProcesoMasMerma).toFixed(2));
      const saldoContabilizadoPlantaLbs = Number((pendienteLabLbs + binesDisponiblesLbs + wipDisponibleLbs + empacadasLbs + mermasTotalesLbs).toFixed(2));
      const deltaTotalLbs = Number((recibidasLbs - saldoContabilizadoPlantaLbs).toFixed(2));
      const cuadreExacto = Math.abs(deltaRecepcionVsBines) < 0.05 && Math.abs(deltaProcesoVsSalida) < 0.05 && Math.abs(deltaTotalLbs) < 0.05;

      const baseRendimientoLbs = consumidoDeBinesLbs > 0 ? consumidoDeBinesLbs : recibidasLbs;
      const productoNetoLbs = Number((wipDisponibleLbs + empacadasLbs).toFixed(2));
      const rendimientoFinalPct = baseRendimientoLbs > 0 ? Number(((productoNetoLbs / baseRendimientoLbs) * 100).toFixed(2)) : 100;
      const mermaFinalPct = baseRendimientoLbs > 0 ? Number(((mermasTotalesLbs / baseRendimientoLbs) * 100).toFixed(2)) : 0;

      return {
        op,
        lotesCount: opLotsValid.length,
        lotesRechazadosCount: opLotsRejected.length,
        binesCount: opBins.length,
        cajetasPassportsCount: opCajetas.length,
        remitidasLbs,
        recibidasLbs,
        difTransporteLbs,
        rechazadasLbs,
        pendienteLabLbs,
        binesGeneradosLbs,
        binesDisponiblesLbs,
        consumidoDeBinesLbs,
        procesadasLbs: consumidoDeBinesLbs,
        wipDisponibleLbs,
        reprocesoDisponibleLbs,
        empacadasLbs,
        totalCajas,
        congelandoLbs,
        camaraFrioLbs,
        despachadasContenedorLbs,
        mermasProcesoLbs,
        mermasEmpaqueLbs,
        mermasTotalesLbs,
        saldoContabilizadoPlantaLbs,
        deltaRecepcionVsBines,
        deltaProcesoVsSalida,
        deltaTotalLbs,
        cuadreExacto,
        rendimientoFinalPct,
        mermaFinalPct
      };
    },

    getAccountingProductCode(lineaOrProd, talla) {
      const prefixMap = { Entero: 'PT-HOSO', IQF: 'PT-IQF', Cola: 'PT-HLSO', Bloque: 'PT-BLK', Descabezado: 'PT-DESC' };
      const pfx = prefixMap[lineaOrProd] || 'PT-EXP';
      const tallaClean = String(talla || 'STD').replace(/[^0-9A-Z]/gi, '');
      return `${pfx}-${tallaClean}`;
    },

    getEstimatedFobPrice(lineaOrProd, talla) {
      const key = `${lineaOrProd}|${talla}`;
      const table = {
        'Entero|10/20': 5.85, 'Entero|20/30': 4.95, 'Entero|30/40': 4.35, 'Entero|40/50': 3.85,
        'IQF|21/25': 6.10, 'IQF|31/35': 5.45, 'IQF|41/50': 4.95, 'IQF|51/60': 4.50,
        'Cola|21/25': 5.90, 'Cola|31/35': 5.25, 'Cola|41/50': 4.70, 'Bloque|41/50': 4.40
      };
      return table[key] || (lineaOrProd === 'IQF' ? 5.10 : lineaOrProd === 'Entero' ? 4.80 : 4.65);
    },

    buildAcosuxBillingSummary(opId) {
      const op = state.ordenesProduccion.find(o => o.id === opId);
      if (!op) return null;
      const reconciliation = this.computeOPReconciliation(opId);
      const allPassports = Object.values(state.passports);
      const opCajetasAll = allPassports.filter(p => p.tipo === 'CAJETA' && p.opId === opId);
      const dispatchedCajetas = opCajetasAll.filter(p => p.etapaActual === 'CONTENEDOR' || p.etapaActual === 'DESPACHADO' || p.estado === 'EMBARCADO' || p.estado === 'DESPACHADO');
      const billingCajetas = dispatchedCajetas.length ? dispatchedCajetas : opCajetasAll;
      const billingQrSet = new Set(billingCajetas.map(c => c.qrId));

      const containers = allPassports
        .filter(p => p.tipo === 'CONTENEDOR' && (p.opId === opId || (p.parentLinks || []).some(l => billingQrSet.has(l.qrId))))
        .map(cnt => {
          const linkedCajetas = (cnt.parentLinks || []).map(l => state.passports[l.qrId]).filter(Boolean);
          const cajasCnt = linkedCajetas.reduce((s, c) => s + (c.detalleTecnico?.cajetasCantidad || 0), 0);
          return {
            qrId: cnt.qrId,
            contenedorNum: cnt.detalleTecnico?.contenedorNum || '—',
            naviera: cnt.detalleTecnico?.naviera || '—',
            puertoDestino: cnt.detalleTecnico?.puertoDestino || op.destino,
            selloNaviero: cnt.detalleTecnico?.selloNaviero || '—',
            selloAduana: cnt.detalleTecnico?.selloAduana || '—',
            booking: cnt.detalleTecnico?.booking || '—',
            estado: cnt.estado,
            librasNetas: cnt.pesos.netoInicialLbs,
            totalCajas: cajasCnt
          };
        });

      const itemMap = new Map();
      billingCajetas.forEach(c => {
        const linea = c.detalleTecnico?.linea || op.producto;
        const talla = c.detalleTecnico?.talla || op.tallaObjetivo;
        const cajLbs = c.detalleTecnico?.cajetaLbs || op.presentacionCajetaLbs;
        const codigoContable = this.getAccountingProductCode(linea, talla);
        const key = `${codigoContable}|${cajLbs}`;
        const precioFobUnitUsd = this.getEstimatedFobPrice(linea, talla);
        if (!itemMap.has(key)) {
          itemMap.set(key, {
            codigoContable,
            cuentaContable: '4.1.01.01 Ventas Exportación Camarón',
            cuentaCosto: '5.1.01.01 Costo de Ventas Exportación',
            descripcion: `${c.detalleTecnico?.presentacion || op.productoTalla}`,
            linea,
            talla,
            cajetaLbs: cajLbs,
            totalCajas: 0,
            librasNetas: 0,
            precioFobUnitUsd,
            subtotalFobUsd: 0,
            qrIds: []
          });
        }
        const row = itemMap.get(key);
        row.totalCajas += (c.detalleTecnico?.cajetasCantidad || 0);
        row.librasNetas = Number((row.librasNetas + c.pesos.netoInicialLbs).toFixed(2));
        row.subtotalFobUsd = Number((row.librasNetas * row.precioFobUnitUsd).toFixed(2));
        row.qrIds.push(c.qrId);
      });
      const lineItems = [...itemMap.values()];
      const totalCajas = lineItems.reduce((s, x) => s + x.totalCajas, 0);
      const totalLibrasNetas = Number(lineItems.reduce((s, x) => s + x.librasNetas, 0).toFixed(2));
      const totalFobUsd = Number(lineItems.reduce((s, x) => s + x.subtotalFobUsd, 0).toFixed(2));

      // Build full origin chain backed by QRs (Lotes / Granjas / Piscinas / Guías / Bines / Cajetas)
      const originMap = new Map();
      const opLots = state.receptionLots.filter(l => l.opId === opId && l.estado !== 'RECHAZADO');
      opLots.forEach(l => {
        originMap.set(l.lotId, {
          lotId: l.lotId,
          granja: l.granja,
          codigoINP: l.codigoINP,
          piscina: l.piscina,
          sector: l.sector,
          guiaFicha: l.guiaFicha,
          certificacion: l.certificacion,
          certCodigo: l.certCodigo,
          certVigencia: l.certVigencia,
          certValid: this.checkCertValidity(l.certVigencia).valid,
          librasRemitidas: l.librasRemitidas,
          librasRecibidas: l.librasRecibidas,
          binIds: [...(l.laboratorio?.binesGeneradosIds || [])],
          cajetaIds: []
        });
      });

      billingCajetas.forEach(c => {
        const lin = this.resolveFullLineage(c.qrId);
        if (!lin) return;
        lin.origins.forEach(o => {
          if (!originMap.has(o.lotId)) {
            originMap.set(o.lotId, {
              lotId: o.lotId,
              granja: o.granja,
              codigoINP: o.codigoINP,
              piscina: o.piscina,
              sector: o.sector,
              guiaFicha: o.guiaFicha,
              certificacion: o.certificacion,
              certCodigo: o.certCodigo,
              certVigencia: o.certVigencia,
              certValid: this.checkCertValidity(o.certVigencia).valid,
              librasRemitidas: o.librasRemitidas || 0,
              librasRecibidas: o.librasRecibidas || 0,
              binIds: [],
              cajetaIds: []
            });
          }
          const entry = originMap.get(o.lotId);
          if (!entry.cajetaIds.includes(c.qrId)) entry.cajetaIds.push(c.qrId);
        });
      });
      const originChain = [...originMap.values()];
      const allCertsValid = originChain.every(o => o.certValid);

      return {
        op,
        reconciliation,
        containers,
        lineItems,
        totalCajas,
        totalLibrasNetas,
        totalFobUsd,
        rendimientoFinalPct: reconciliation.rendimientoFinalPct,
        originChain,
        backingQrIds: [...containers.map(c => c.qrId), ...billingCajetas.map(c => c.qrId)],
        allCertsValid
      };
    },

    buildAcosuxExportData(opId) {
      const sum = this.buildAcosuxBillingSummary(opId);
      if (!sum) return null;
      const cntText = sum.containers.map(c => c.contenedorNum).join(' | ') || 'PENDIENTE';
      const navText = sum.containers.map(c => c.naviera).join(' | ') || '—';
      const selloNavText = sum.containers.map(c => c.selloNaviero).join(' | ') || '—';
      const selloAdText = sum.containers.map(c => c.selloAduana).join(' | ') || '—';
      const lotesTxt = sum.originChain.map(o => `${o.lotId}(${o.piscina})`).join(' ; ');
      const guiasTxt = sum.originChain.map(o => o.guiaFicha).join(' ; ');

      const invoiceHeader = [
        'CodEmpresa_Acosux', 'RUC_Emisor', 'Fecha_Emision', 'Orden_Produccion', 'Estado_OP',
        'Cliente', 'Puerto_Destino', 'Contenedor', 'Naviera', 'Sello_Naviero', 'Sello_Aduana',
        'Codigo_Contable', 'Cuenta_Ingreso', 'Producto_Talla', 'Presentacion_Caja_Lbs',
        'Total_Cajas', 'Libras_Netas', 'Precio_FOB_USD', 'Total_FOB_USD', 'Rendimiento_Final_Pct',
        'Lotes_Piscinas_Origen', 'Guias_Pesca', 'Respaldo_QR', 'Comprobante_Acosux', 'Sello_Auditoria'
      ];
      const invoiceRows = sum.lineItems.map(item => [
        state.meta.codEmpresaAcosux, state.meta.ruc, todayISO(), sum.op.id, sum.op.estado,
        sum.op.cliente, sum.op.destino, cntText, navText, selloNavText, selloAdText,
        item.codigoContable, item.cuentaContable, item.descripcion, item.cajetaLbs,
        item.totalCajas, item.librasNetas, item.precioFobUnitUsd, item.subtotalFobUsd,
        sum.rendimientoFinalPct, lotesTxt, guiasTxt, item.qrIds.join(' ; '),
        sum.op.acosuxComprobante || 'PENDIENTE_CONFIRMACION', sum.op.acosuxSelloAuditoria || 'SIN_SELLO'
      ]);

      const r = sum.reconciliation;
      const reconRows = [
        ['Concepto de Cuadre de Masa', 'Libras (lb)', 'Observación / Consistencia'],
        ['Libras Remitidas de Piscina', r.remitidasLbs, `${r.lotesCount} lote(s) aprobados`],
        ['Diferencia en Transporte', r.difTransporteLbs, 'Remitidas - Recibidas en Andén'],
        ['Libras Recibidas en Planta', r.recibidasLbs, 'Base 100% de masa recibida'],
        ['Pendiente en Laboratorio', r.pendienteLabLbs, 'Lotes en análisis de calidad'],
        ['Saldo Disponible en Bines', r.binesDisponiblesLbs, `${r.binesCount} bines registrados`],
        ['Consumido a Línea de Proceso', r.consumidoDeBinesLbs, 'Entrada neta a transformación'],
        ['En Proceso / Reproceso (WIP)', r.wipDisponibleLbs, `Incluye ${r.reprocesoDisponibleLbs} lb reproceso`],
        ['Empacado en Congelación', r.congelandoLbs, 'Túneles y Salmuera'],
        ['Disponible en Cámara de Frío', r.camaraFrioLbs, 'Stock refrigerado'],
        ['Despachado en Contenedor', r.despachadasContenedorLbs, cntText],
        ['Mermas Totales Acumuladas', r.mermasTotalesLbs, `${r.mermaFinalPct}% sobre masa procesada`],
        ['Diferencia de Cuadre (Delta)', r.deltaTotalLbs, r.cuadreExacto ? 'CUADRE EXACTO (0.00 lb)' : 'DESCUADRE DETECTADO']
      ];

      const traceRows = [
        ['Lote_ID', 'Camaronera_Granja', 'Codigo_INP', 'Piscina', 'Sector', 'Guia_Pesca', 'Certificacion', 'Vigencia_Cert', 'Lbs_Remitidas', 'Lbs_Recibidas', 'Bines_QR', 'Cajetas_QR'],
        ...sum.originChain.map(o => [
          o.lotId, o.granja, o.codigoINP, o.piscina, o.sector, o.guiaFicha,
          `${o.certificacion} (${o.certCodigo})`, o.certVigencia,
          o.librasRemitidas, o.librasRecibidas, o.binIds.join(' ; '), o.cajetaIds.join(' ; ')
        ])
      ];

      return {
        csvRows: [invoiceHeader, ...invoiceRows],
        xlsxSheets: [
          { name: 'Facturacion_Acosux', rows: [invoiceHeader, ...invoiceRows] },
          { name: 'Cuadre_Masa_OP', rows: reconRows },
          { name: 'Cadena_Trazabilidad_QR', rows: traceRows }
        ]
      };
    },

    async confirmSendOPToAcosux(opId) {
      const op = state.ordenesProduccion.find(o => o.id === opId);
      if (!op) return { ok: false, error: 'Orden de Producción no encontrada.' };
      if (op.estado === 'ENVIADO_ACOSUX') {
        this.logAudit('ACOSUX', 'VALIDACION', state.meta.operadorActivo, opId, 'BLOQUEO_REENVIO_OP', `Reenvío bloqueado por idempotencia: ${opId} ya fue enviada a Acosux (${op.acosuxComprobante}).`);
        await StorageEngine.save(state);
        return { ok: false, error: `La OP ${opId} ya fue enviada a Acosux (${op.acosuxComprobante}).` };
      }
      if (op.estado !== 'EMBARCADA_ACOSUX') {
        return { ok: false, error: `Solo las OPs con estado "Embarcada - Lista para Acosux" pueden enviarse a facturación. Estado actual: ${op.estado}.` };
      }
      const summary = this.buildAcosuxBillingSummary(opId);
      if (!summary.reconciliation.cuadreExacto) {
        return { ok: false, error: `Cuadre inconsistente (Δ ${summary.reconciliation.deltaTotalLbs} lb). Concilie antes de enviar a Acosux.` };
      }
      if (!summary.allCertsValid) {
        this.logAudit('ACOSUX', 'VALIDACION', state.meta.operadorActivo, opId, 'BLOQUEO_CERTIFICACION', `Envío a Acosux bloqueado: certificación vencida en cadena de origen de ${opId}.`);
        await StorageEngine.save(state);
        return { ok: false, error: `Envío bloqueado: existe una certificación vencida en los lotes de origen de ${opId}.` };
      }

      const now = new Date().toISOString();
      const sentCount = state.ordenesProduccion.filter(o => o.estado === 'ENVIADO_ACOSUX').length + 1;
      const comprobante = `ACX-FAC-2026-${String(90100 + sentCount * 11)}`;
      const sello = computeHash(`${opId}|${comprobante}|${summary.totalLibrasNetas}|${summary.totalFobUsd}|${now}`);

      op.estado = 'ENVIADO_ACOSUX';
      op.acosuxComprobante = comprobante;
      op.acosuxEnviadoEn = now;
      op.acosuxSelloAuditoria = sello;
      op.acosuxMontoFobUsd = summary.totalFobUsd;

      // Synchronize any pending accounting queue documents for this OP
      state.acosuxQueue.filter(d => d.opId === opId && d.estado === 'PENDIENTE').forEach(d => {
        d.estado = 'SINCRONIZADO';
        d.comprobanteAcosux = comprobante;
        d.sincronizadoEn = now;
      });

      // Append consolidated export invoice voucher in Acosux queue
      const docId = this.nextCode('ACX-DOC-', 'acosux', 4);
      const cntRef = summary.containers.map(c => c.contenedorNum).join(', ') || op.contenedorDespacho || op.id;
      state.acosuxQueue.unshift({
        id: docId,
        fecha: now,
        tipo: 'FACTURA_EXPORTACION',
        opId: op.id,
        documentoRef: `FAC ${cntRef} · ${fmtInt(summary.totalCajas)} cajas`,
        qrIds: summary.backingQrIds,
        libras: summary.totalLibrasNetas,
        costoUnitarioUsd: summary.totalLibrasNetas > 0 ? Number((summary.totalFobUsd / summary.totalLibrasNetas).toFixed(2)) : 0,
        montoTotalUsd: summary.totalFobUsd,
        cuentaDebe: '1.1.02.01 Clientes del Exterior (Exportación)',
        cuentaHaber: '4.1.01.01 Ventas Exportación Camarón',
        centroCosto: 'CC-FAC-EXP',
        estado: 'SINCRONIZADO',
        comprobanteAcosux: comprobante,
        sincronizadoEn: now,
        hashIntegridad: sello
      });

      this.logAudit('ACOSUX', 'ACOSUX', state.meta.operadorActivo, op.id, 'ENVIO_FACTURACION_ACOSUX', `OP ${op.id} (${op.cliente}) enviada a Acosux ERP · ${fmtInt(summary.totalCajas)} cajas / ${fmtLbs(summary.totalLibrasNetas)} lb · FOB ${fmtUsd(summary.totalFobUsd)} · Comprobante ${comprobante} · Sello ${sello}.`);
      await StorageEngine.save(state);
      return { ok: true, op, comprobante, sello, summary };
    },

    // =======================================================================
    // REAL-TIME KPI CALCULATIONS (+ 100% OP COMPLETION DETECTION)
    // =======================================================================
    computeKPIs() {
      const all = Object.values(state.passports);

      const pendingLots = state.receptionLots.filter(l => l.estado === 'EN_LABORATORIO');
      const rejectedLots = state.receptionLots.filter(l => l.estado === 'RECHAZADO');
      const lbsPendienteLab = pendingLots.reduce((s, l) => s + l.librasRecibidas, 0);
      const activeBins = all.filter(p => p.tipo === 'BIN' && p.pesos.disponibleLbs > 0);
      const lbsBinAprobado = activeBins.filter(p => p.estado === 'APROBADO').reduce((s, p) => s + p.pesos.disponibleLbs, 0);
      const lbsRecepcionLab = lbsPendienteLab + lbsBinAprobado;

      const activeProcess = all.filter(p => (p.tipo === 'LOTE_PROCESO' || p.tipo === 'REPROCESO') && p.pesos.disponibleLbs > 0);
      const lbsLineaProceso = activeProcess.reduce((s, p) => s + p.pesos.disponibleLbs, 0);
      const lbsReproceso = activeProcess.filter(p => p.tipo === 'REPROCESO').reduce((s, p) => s + p.pesos.disponibleLbs, 0);

      const freezing = all.filter(p => p.tipo === 'CAJETA' && p.etapaActual === 'CONGELACION');
      const lbsCongelacionTunel = freezing.filter(p => p.detalleTecnico.metodoCongelacion === 'TUNEL').reduce((s, p) => s + p.pesos.netoInicialLbs, 0);
      const lbsCongelacionSalmuera = freezing.filter(p => p.detalleTecnico.metodoCongelacion === 'SALMUERA').reduce((s, p) => s + p.pesos.netoInicialLbs, 0);
      const lbsCongelacionTotal = lbsCongelacionTunel + lbsCongelacionSalmuera;

      const coldRoom = all.filter(p => p.tipo === 'CAJETA' && p.etapaActual === 'CAMARA_FRIO' && p.pesos.disponibleLbs > 0);
      const lbsCamaraFrio = coldRoom.reduce((s, p) => s + p.pesos.disponibleLbs, 0);
      const cajetasCamaraFrio = coldRoom.reduce((s, p) => s + (p.detalleTecnico.cajetasCantidad || 0), 0);

      const containers = all.filter(p => p.tipo === 'CONTENEDOR');
      const lbsContenedores = containers.reduce((s, p) => s + p.pesos.netoInicialLbs, 0);

      const transforms = all.filter(p => p.tipo === 'LOTE_PROCESO' || p.tipo === 'REPROCESO' || (p.tipo === 'CAJETA' && p.pesos.brutoLbs > 0));
      const totalIn = transforms.reduce((s, p) => s + p.pesos.brutoLbs, 0);
      const totalOut = transforms.reduce((s, p) => s + p.pesos.netoInicialLbs, 0);
      const totalMermaLbs = transforms.reduce((s, p) => s + p.pesos.mermaLbs, 0);
      const rendimientoGlobalPct = totalIn > 0 ? (totalOut / totalIn) * 100 : 100;
      const mermaGlobalPct = totalIn > 0 ? (totalMermaLbs / totalIn) * 100 : 0;

      // Per-OP progress + contributing harvest lots + 100% completion flag
      const opProgress = state.ordenesProduccion.map(op => {
        const opCajetas = all.filter(p => p.tipo === 'CAJETA' && p.opId === op.id);
        const recibidoLbs = state.receptionLots.filter(l => l.opId === op.id && l.estado !== 'RECHAZADO').reduce((s, l) => s + l.librasRecibidas, 0);
        const congelandoLbs = opCajetas.filter(p => p.etapaActual === 'CONGELACION').reduce((s, p) => s + p.pesos.netoInicialLbs, 0);
        const camaraLbs = opCajetas.filter(p => p.etapaActual === 'CAMARA_FRIO' && p.pesos.disponibleLbs > 0).reduce((s, p) => s + p.pesos.disponibleLbs, 0);
        const embarcadoLbs = opCajetas.filter(p => p.etapaActual === 'CONTENEDOR' || p.etapaActual === 'DESPACHADO' || p.estado === 'EMBARCADO' || p.estado === 'DESPACHADO').reduce((s, p) => s + p.pesos.netoInicialLbs, 0);
        const empacadoTotalLbs = congelandoLbs + camaraLbs + embarcadoLbs;
        const cajetasEmpacadas = opCajetas.reduce((s, p) => s + (p.detalleTecnico.cajetasCantidad || 0), 0);
        const pctAvance = Math.min(100, op.librasMeta > 0 ? (empacadoTotalLbs / op.librasMeta) * 100 : 0);

        const contributingLotSet = new Set();
        opCajetas.forEach(c => {
          const lin = this.resolveFullLineage(c.qrId);
          if (lin) lin.originLotIds.forEach(lid => contributingLotSet.add(lid));
        });
        const contributingLots = [...contributingLotSet];
        const isCompleted100 = empacadoTotalLbs >= op.librasMeta - 0.01;
        const isReadyInColdRoom100 = camaraLbs >= op.librasMeta - 0.01 && op.estado !== 'EMBARCADA_ACOSUX' && op.estado !== 'ENVIADO_ACOSUX';

        return {
          ...op, recibidoLbs, congelandoLbs, camaraLbs, embarcadoLbs, empacadoTotalLbs, cajetasEmpacadas,
          pctAvance: Number(pctAvance.toFixed(1)),
          contributingLots,
          contributingCajetaIds: opCajetas.map(c => c.qrId),
          isCompleted100,
          isReadyInColdRoom100
        };
      });
      const avgOpAvance = opProgress.length ? opProgress.reduce((s, o) => s + o.pctAvance, 0) / opProgress.length : 0;
      const completedOps100 = opProgress.filter(o => o.isCompleted100);
      const readyForAcosuxOps = opProgress.filter(o => o.estado === 'EMBARCADA_ACOSUX');

      const alerts = [];
      completedOps100.forEach(o => {
        if (o.estado === 'ENVIADO_ACOSUX') {
          alerts.push({ level: 'success', module: 'acosux', subTab: 'envio', title: `${o.id} Enviada a Acosux — Lista para Facturar`, detail: `${o.cliente} · Comprobante ${o.acosuxComprobante || 'emitido'} · ${fmtLbs(o.embarcadoLbs)} lb.` });
        } else if (o.estado === 'EMBARCADA_ACOSUX') {
          alerts.push({ level: 'warning', module: 'acosux', subTab: 'envio', title: `${o.id} Embarcada — Lista para Enviar a Acosux`, detail: `${o.cliente} · ${fmtLbs(o.embarcadoLbs)} lb embarcadas desde ${o.contributingLots.join(', ')}.` });
        } else {
          alerts.push({ level: 'success', module: 'frio', subTab: 'contenedores', title: `OP ${o.id} completó 100% de sus libras (${fmtLbs(o.empacadoTotalLbs)} lb)`, detail: `Lotes aportantes: ${o.contributingLots.join(', ')} · ${fmtLbs(o.camaraLbs)} lb listas en Cámara de Frío para embarque.` });
        }
      });
      pendingLots.forEach(l => {
        alerts.push({ level: 'info', module: 'recepcion', subTab: 'laboratorio', title: `Lote ${l.lotId} esperando aprobación de Laboratorio`, detail: `${fmtLbs(l.librasRecibidas)} lb · ${l.granja} (Piscina ${l.piscina}) · SO2 ${l.metabisulfitoPpm} ppm.` });
      });
      rejectedLots.forEach(l => {
        alerts.push({ level: 'error', module: 'recepcion', subTab: 'laboratorio', title: `Lote ${l.lotId} rechazado y bloqueado`, detail: l.laboratorio.motivoRechazo || 'Bloqueado por control de calidad.' });
      });
      const pendingAcosux = state.acosuxQueue.filter(a => a.estado === 'PENDIENTE').length;
      if (pendingAcosux > 0) {
        alerts.push({ level: 'warning', module: 'acosux', subTab: 'envio', title: `${pendingAcosux} asientos contables pendientes de Acosux`, detail: `Listos para transmisión con control de idempotencia.` });
      }

      return {
        lbsRecepcionLab, lbsPendienteLab, lbsBinAprobado, pendingLotsCount: pendingLots.length,
        activeBinsCount: activeBins.length,
        lbsLineaProceso, lbsReproceso, activeProcessCount: activeProcess.length,
        lbsCongelacionTotal, lbsCongelacionTunel, lbsCongelacionSalmuera, freezingCount: freezing.length,
        lbsCamaraFrio, cajetasCamaraFrio, coldRoomCount: coldRoom.length,
        lbsContenedores, containersCount: containers.length,
        rendimientoGlobalPct, mermaGlobalPct, totalMermaLbs,
        opProgress, completedOps100, readyForAcosuxOps, avgOpAvance, alerts, pendingAcosux
      };
    }
  };

  // =========================================================================
  // 6. UI CONTROLLER & 6 MODULE RENDERERS
  // =========================================================================
  const NAV_ITEMS = [
    { id: 'dashboard', label: 'Dashboard de Planta', subtitle: 'Torre de control de trazabilidad acumulativa y saldos en tiempo real', icon: 'dashboard' },
    { id: 'recepcion', label: 'Órdenes y Recepción/Laboratorio', subtitle: 'Órdenes de producción, ingreso de lotes de pesca, aprobación de laboratorio y nacimiento de QR por Bin', icon: 'recepcion' },
    { id: 'proceso', label: 'Proceso, Reproceso y Empaque', subtitle: 'Combinación multi-bin, transformación por línea, reproceso, cálculo de cajetas (2/4 lbs) y etiquetas térmicas', icon: 'proceso' },
    { id: 'terminal', label: 'Terminal Móvil / Escáner QR', subtitle: 'Lectura de pasaporte digital vivo, cadena acumulada y captura en piso', icon: 'terminal' },
    { id: 'frio', label: 'Cámara de Frío y Embarques', subtitle: 'Inventario congelado por cámara/rack y estiba de contenedores reefer', icon: 'frio' },
    { id: 'acosux', label: 'Integración Acosux y Auditoría', subtitle: 'Envío de asientos contables a Acosux ERP y bitácora inmutable de control', icon: 'acosux' }
  ];

  const UI = {
    activeModule: 'dashboard',
    subTabs: {
      recepcion: 'ordenes',
      proceso: 'empaque',
      frio: 'inventario',
      acosux: 'envio'
    },
    selectedLabLotId: null,
    binFilterLot: 'TODOS',
    packMode: 'EMPAQUE_CAJETAS',
    packCajetaLbs: 2,
    packFilterOpOnly: false,
    terminalSelectedQr: 'CAJ-26201-03',
    terminalStation: 'EST_3',
    terminalOperator: 'Op. K. Suárez — Terminal RF-04',
    terminalQuickSearch: '',
    frioFilterCamara: 'TODAS',
    frioFilterEstante: '',
    frioFilterOp: 'TODAS',
    frioFilterTalla: 'TODAS',
    frioFilterLot: 'TODOS',
    dispatchActiveContainerQr: null,
    dispatchTargetOpId: 'OP-2026-201',
    drawerQrId: null,
    thermalQrId: null,
    acosuxPreviewId: null,
    acosuxReconcileOpId: 'OP-2026-201',
    acosuxAuditQr: 'CAJ-26201-03',
    acosuxAuditSearch: '',
    acosuxModalOpId: null,
    dashboardRightTab: 'qr',
    auditFilter: 'TODOS',
    cameraStream: null,

    toast(message, type = 'success') {
      const container = document.getElementById('toast-container');
      if (!container) return;
      const colorVar = type === 'error' ? 'var(--error)' : type === 'warning' ? 'var(--warning)' : 'var(--success)';
      const el = document.createElement('div');
      el.className = 'toast-enter pointer-events-auto surface-card p-3 shadow-lg flex items-start gap-2.5 text-xs';
      el.style.borderLeft = `3px solid ${colorVar}`;
      el.innerHTML = `
        <div class="w-2 h-2 rounded-full mt-1 shrink-0" style="background-color:${colorVar};"></div>
        <div class="flex-1 text-[var(--foreground)] font-medium">${esc(message)}</div>
      `;
      container.appendChild(el);
      setTimeout(() => { el.style.opacity = '0'; el.style.transition = 'opacity 200ms'; setTimeout(() => el.remove(), 220); }, 4500);
    },

    toggleSidebar(open) {
      const sb = document.getElementById('sidebar');
      const bd = document.getElementById('sidebar-backdrop');
      if (!sb || !bd) return;
      sb.classList.toggle('-translate-x-full', !open);
      bd.classList.toggle('hidden', !open);
    },

    navigate(moduleId, subTab = null) {
      this.stopCamera();
      this.activeModule = moduleId;
      if (subTab && this.subTabs[moduleId] !== undefined) this.subTabs[moduleId] = subTab;
      this.toggleSidebar(false);
      this.render();
    },

    setSubTab(moduleId, tab) {
      this.subTabs[moduleId] = tab;
      this.render();
    },

    handleGlobalSearch(e) {
      e.preventDefault();
      const inp = document.getElementById('global-qr-search');
      const q = (inp?.value || '').trim().toUpperCase();
      if (!q) return;
      const exact = state.passports[q] || Object.values(state.passports).find(p =>
        p.qrId.toUpperCase().includes(q) ||
        (p.lotId || '').toUpperCase() === q ||
        (p.origen?.guiaFicha || '').toUpperCase().includes(q) ||
        (p.detalleTecnico?.contenedorNum || '').toUpperCase().includes(q)
      );
      if (exact) {
        playBeep(true);
        this.openPassportDrawer(exact.qrId);
        inp.value = '';
      } else {
        playBeep(false);
        this.toast(`No se encontró ningún Pasaporte QR que coincida con "${q}".`, 'error');
      }
    },

    qrChip(qrId) {
      return `<button type="button" class="qr-chip" onclick="UI.openPassportDrawer('${esc(qrId)}')">${ICONS.qrSmall}<span>${esc(qrId)}</span></button>`;
    },

    statusBadge(estado) {
      const map = {
        APROBADO: ['badge-success', 'Aprobado'],
        VIGENTE: ['badge-success', 'Vigente'],
        SINCRONIZADO: ['badge-success', 'Sincronizado'],
        DESPACHADO: ['badge-success', 'Despachado'],
        EMBARCADO: ['badge-success', 'Embarcado'],
        EMBARCADA_ACOSUX: ['badge-warning', 'Embarcada - Lista para Acosux'],
        ENVIADO_ACOSUX: ['badge-success', 'Enviado a Acosux - Listo para Facturar'],
        ALMACENADO: ['badge-primary', 'En Cámara'],
        CONGELANDO: ['badge-info', 'Congelando'],
        EN_PROCESO: ['badge-primary', 'En Proceso'],
        EN_CARGA: ['badge-info', 'En Carga'],
        ACTIVA: ['badge-primary', 'Activa'],
        EN_LABORATORIO: ['badge-warning', 'Pendiente Lab'],
        PENDIENTE: ['badge-warning', 'Pendiente'],
        POR_VENCER: ['badge-warning', 'Por Vencer'],
        AGOTADO: ['badge-neutral', 'Saldo Agotado'],
        CUARENTENA: ['badge-error', 'Cuarentena'],
        RECHAZADO: ['badge-error', 'Rechazado · Bloqueado'],
        VENCIDA: ['badge-error', 'Vencida'],
        BLOQUEADO: ['badge-error', 'Bloqueado']
      };
      const [cls, txt] = map[estado] || ['badge-neutral', estado || '—'];
      return `<span class="badge ${cls}">${esc(txt)}</span>`;
    },

    renderSidebar() {
      const k = Engine.computeKPIs();
      const nav = document.getElementById('sidebar-nav');
      if (!nav) return;

      const readyBillingCount = (k.readyForAcosuxOps || []).length;
      const counts = {
        recepcion: k.pendingLotsCount > 0 ? { text: `${k.pendingLotsCount} Lab`, cls: 'badge-warning' } : null,
        proceso: k.freezingCount > 0 ? { text: `${k.freezingCount} Cong.`, cls: 'badge-info' } : null,
        frio: k.coldRoomCount > 0 ? { text: `${k.coldRoomCount} Stock`, cls: 'badge-primary' } : null,
        acosux: readyBillingCount > 0
          ? { text: `${readyBillingCount} OP`, cls: 'badge-warning' }
          : k.pendingAcosux > 0 ? { text: `${k.pendingAcosux} Pend.`, cls: 'badge-warning' } : null
      };

      nav.innerHTML = NAV_ITEMS.map(item => {
        const active = item.id === this.activeModule;
        const b = counts[item.id];
        return `
          <button type="button" class="nav-btn ${active ? 'active' : ''}" onclick="UI.navigate('${item.id}')">
            <span class="shrink-0">${ICONS[item.icon]}</span>
            <span class="flex-1 truncate">${esc(item.label)}</span>
            ${b ? `<span class="badge ${b.cls}" style="font-size:11px;padding:1px 6px;">${esc(b.text)}</span>` : ''}
          </button>
        `;
      }).join('');
    },

    renderHeader() {
      const meta = NAV_ITEMS.find(n => n.id === this.activeModule) || NAV_ITEMS[0];
      document.getElementById('page-title').textContent = meta.label;
      document.getElementById('page-subtitle').textContent = meta.subtitle;
    },

    render() {
      this.renderSidebar();
      this.renderHeader();
      const main = document.getElementById('main-content');
      if (!main) return;
      if (this.activeModule === 'dashboard') main.innerHTML = this.viewDashboard();
      else if (this.activeModule === 'recepcion') main.innerHTML = this.viewRecepcion();
      else if (this.activeModule === 'proceso') main.innerHTML = this.viewProceso();
      else if (this.activeModule === 'terminal') main.innerHTML = this.viewTerminal();
      else if (this.activeModule === 'frio') main.innerHTML = this.viewFrio();
      else if (this.activeModule === 'acosux') main.innerHTML = this.viewAcosux();

      if (this.activeModule === 'recepcion' && this.subTabs.recepcion === 'laboratorio') this.updateLabBinSplitPreview();
      if (this.activeModule === 'proceso' && this.subTabs.proceso === 'empaque') this.recalcTransformPreview();
      if (this.activeModule === 'proceso' && this.subTabs.proceso === 'reproceso') this.recalcReworkPreview();
      if (this.drawerQrId) this.renderPassportDrawerContent(this.drawerQrId);
      if (this.acosuxModalOpId) this.renderAcosuxModalContent(this.acosuxModalOpId);
    },

    // =======================================================================
    // MODULE 1: DASHBOARD DE PLANTA
    // =======================================================================
    viewDashboard() {
      const k = Engine.computeKPIs();
      const tunelPct = k.lbsCongelacionTotal > 0 ? Math.round((k.lbsCongelacionTunel / k.lbsCongelacionTotal) * 100) : 0;
      const salmPct = k.lbsCongelacionTotal > 0 ? 100 - tunelPct : 0;

      const flowStages = [
        { label: 'Recepción / Lab', lbs: k.lbsRecepcionLab, sub: `${k.pendingLotsCount} lotes lab · ${k.activeBinsCount} bines`, color: 'var(--chart-1)', mod: 'recepcion', tab: 'laboratorio' },
        { label: 'Proceso / Reproceso', lbs: k.lbsLineaProceso, sub: `${k.activeProcessCount} lotes en piso`, color: 'var(--chart-3)', mod: 'proceso', tab: 'empaque' },
        { label: 'Congelación', lbs: k.lbsCongelacionTotal, sub: `${k.freezingCount} tandas activas`, color: 'var(--chart-2)', mod: 'proceso', tab: 'congelacion' },
        { label: 'Cámara de Frío', lbs: k.lbsCamaraFrio, sub: `${fmtInt(k.cajetasCamaraFrio)} cajetas`, color: 'var(--primary)', mod: 'frio', tab: 'inventario' },
        { label: 'Contenedores', lbs: k.lbsContenedores, sub: `${k.containersCount} reefers`, color: 'var(--success)', mod: 'frio', tab: 'contenedores' }
      ];

      const recentEvents = Object.values(state.passports)
        .flatMap(p => (p.eventos || []).map(ev => ({ ...ev, qrId: p.qrId, opId: p.opId, tipo: p.tipo })))
        .sort((a, b) => new Date(b.timestamp) - new Date(a.timestamp))
        .slice(0, 7);

      return `
        <section class="grid grid-cols-1 sm:grid-cols-2 xl:grid-cols-3 gap-4" aria-label="Indicadores clave de planta">
          <div class="surface-card p-4 flex flex-col justify-between gap-2">
            <div class="flex items-center justify-between gap-2">
              <span class="text-xs font-semibold text-[var(--muted-foreground)] uppercase tracking-wide">Recepción / Laboratorio</span>
              <span class="badge badge-primary">${k.activeBinsCount} bines · ${k.pendingLotsCount} lab</span>
            </div>
            <div class="flex items-baseline gap-2">
              <span class="text-2xl font-bold tabular-nums">${fmtLbs(k.lbsRecepcionLab)}</span>
              <span class="text-xs text-[var(--muted-foreground)]">lbs activas</span>
            </div>
            <div class="flex flex-wrap gap-x-3 gap-y-1 text-xs text-[var(--muted-foreground)] pt-2 border-t border-[var(--border)]">
              <span>Bines aprobados: <strong class="text-[var(--foreground)] tabular-nums">${fmtLbs(k.lbsBinAprobado)} lb</strong></span>
              <span>En Lab: <strong class="tabular-nums" style="color:var(--warning);">${fmtLbs(k.lbsPendienteLab)} lb</strong></span>
            </div>
          </div>

          <div class="surface-card p-4 flex flex-col justify-between gap-2">
            <div class="flex items-center justify-between gap-2">
              <span class="text-xs font-semibold text-[var(--muted-foreground)] uppercase tracking-wide">Línea de Proceso</span>
              <span class="badge badge-info">${k.activeProcessCount} lotes en piso</span>
            </div>
            <div class="flex items-baseline gap-2">
              <span class="text-2xl font-bold tabular-nums">${fmtLbs(k.lbsLineaProceso)}</span>
              <span class="text-xs text-[var(--muted-foreground)]">lbs WIP</span>
            </div>
            <div class="flex items-center justify-between text-xs text-[var(--muted-foreground)] pt-2 border-t border-[var(--border)]">
              <span>Línea proceso: <strong class="text-[var(--foreground)] tabular-nums">${fmtLbs(k.lbsLineaProceso - k.lbsReproceso)} lb</strong></span>
              <span>Reproceso: <strong class="tabular-nums" style="color:var(--warning);">${fmtLbs(k.lbsReproceso)} lb</strong></span>
            </div>
          </div>

          <div class="surface-card p-4 flex flex-col justify-between gap-2">
            <div class="flex items-center justify-between gap-2">
              <span class="text-xs font-semibold text-[var(--muted-foreground)] uppercase tracking-wide">Congelación (Túneles vs Salmuera)</span>
              <span class="badge badge-info">${k.freezingCount} tandas</span>
            </div>
            <div class="flex items-baseline gap-2">
              <span class="text-2xl font-bold tabular-nums">${fmtLbs(k.lbsCongelacionTotal)}</span>
              <span class="text-xs text-[var(--muted-foreground)]">lbs en ciclo</span>
            </div>
            <div class="space-y-1.5 pt-2 border-t border-[var(--border)]">
              <div class="flex h-2 w-full rounded-full overflow-hidden" style="background-color:color-mix(in srgb, var(--foreground) 9%, transparent);">
                <div style="width:${tunelPct}%;background-color:var(--chart-2);"></div>
                <div style="width:${salmPct}%;background-color:var(--chart-4);"></div>
              </div>
              <div class="flex items-center justify-between text-xs text-[var(--muted-foreground)]">
                <span>Túneles/IQF: <strong class="text-[var(--foreground)] tabular-nums">${fmtLbs(k.lbsCongelacionTunel)} lb</strong> (${tunelPct}%)</span>
                <span>Salmuera: <strong class="text-[var(--foreground)] tabular-nums">${fmtLbs(k.lbsCongelacionSalmuera)} lb</strong> (${salmPct}%)</span>
              </div>
            </div>
          </div>

          <div class="kpi-cold-room p-4 flex flex-col justify-between gap-2">
            <div class="flex items-center justify-between gap-2">
              <span class="flex items-center gap-1.5 text-xs font-semibold uppercase tracking-wide" style="color: #8DEAF7;">
                <svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M2 12h20M12 2v20M20 16l-4-4 4-4M4 8l4 4-4 4M16 4l-4 4-4-4M8 20l4-4 4 4"/></svg>
                Cámara de Frío
              </span>
              <span class="font-mono text-xs font-bold px-2 py-0.5 rounded-md" style="background: rgba(34, 184, 207, 0.22); color: #5CE6FA; border: 1px solid rgba(34, 184, 207, 0.45);">-19.8 °C</span>
            </div>
            <div class="flex items-baseline gap-2">
              <span class="text-2xl font-extrabold tabular-nums" style="color: #47DDF2;">${fmtLbs(k.lbsCamaraFrio)}</span>
              <span class="text-xs text-[var(--muted-foreground)]">lbs disponibles</span>
            </div>
            <div class="flex items-center justify-between text-xs pt-2 border-t" style="border-color: rgba(34, 184, 207, 0.24); color: #A6C8D9;">
              <span>Stock: <strong class="text-[var(--foreground)] tabular-nums">${fmtInt(k.cajetasCamaraFrio)} cajetas</strong></span>
              <span>Reefers: <strong class="text-[var(--foreground)] tabular-nums">${fmtLbs(k.lbsContenedores)} lb</strong></span>
            </div>
          </div>

          <div class="surface-card p-4 flex flex-col justify-between gap-2">
            <div class="flex items-center justify-between gap-2">
              <span class="text-xs font-semibold text-[var(--muted-foreground)] uppercase tracking-wide">Rendimiento / Merma Global</span>
              <span class="badge ${k.rendimientoGlobalPct >= 70 ? 'badge-success' : 'badge-warning'}">Balance masa</span>
            </div>
            <div class="flex items-baseline gap-3">
              <span class="text-2xl font-extrabold tabular-nums" style="color:var(--success);">${fmtPct(k.rendimientoGlobalPct)}</span>
              <span class="text-sm font-semibold tabular-nums" style="color:var(--warning);">Merma ${fmtPct(k.mermaGlobalPct)}</span>
            </div>
            <div class="flex items-center justify-between text-xs text-[var(--muted-foreground)] pt-2 border-t border-[var(--border)]">
              <span>Merma acumulada proceso/reproceso:</span>
              <strong class="text-[var(--foreground)] tabular-nums">${fmtLbs(k.totalMermaLbs)} lb</strong>
            </div>
          </div>

          <div class="surface-card p-4 flex flex-col justify-between gap-2">
            <div class="flex items-center justify-between gap-2">
              <span class="text-xs font-semibold text-[var(--muted-foreground)] uppercase tracking-wide">Avance Órdenes Activas</span>
              <span class="badge badge-primary">${k.opProgress.length} OPs</span>
            </div>
            <div class="flex items-baseline gap-2">
              <span class="text-2xl font-extrabold tabular-nums">${fmtPct(k.avgOpAvance)}</span>
              <span class="text-xs text-[var(--muted-foreground)]">promedio empacado</span>
            </div>
            <div class="space-y-1.5 pt-2 border-t border-[var(--border)]">
              <div class="progress-track"><div class="progress-fill" style="width:${k.avgOpAvance}%;background-color:var(--primary);"></div></div>
              <div class="flex items-center justify-between text-xs text-[var(--muted-foreground)]">
                <span>Meta global: <strong class="text-[var(--foreground)] tabular-nums">${fmtLbs(k.opProgress.reduce((s, o) => s + o.librasMeta, 0))} lb</strong></span>
                <span>Acosux pend.: <strong class="text-[var(--foreground)] tabular-nums">${k.pendingAcosux}</strong></span>
              </div>
            </div>
          </div>
        </section>

        <section class="surface-card p-4">
          <div class="flex flex-wrap items-center justify-between gap-2 mb-3">
            <div>
              <h2 class="text-sm font-bold">Flujo Acumulativo de Planta en Tiempo Real</h2>
              <p class="text-xs text-[var(--muted-foreground)]">Distribución de libras activas por etapa del Pasaporte Digital QR</p>
            </div>
            <div class="flex items-center gap-2">
              <button type="button" class="btn-secondary text-xs" onclick="UI.navigate('recepcion','laboratorio')">Aprobar Lotes Lab</button>
              <button type="button" class="btn-primary text-xs" onclick="UI.navigate('proceso','empaque')">Empacar Cajetas</button>
            </div>
          </div>
          <div class="grid grid-cols-2 sm:grid-cols-3 lg:grid-cols-5 gap-3">
            ${flowStages.map((st, idx) => `
              <button type="button" onclick="UI.navigate('${st.mod}','${st.tab}')" class="surface-subtle p-3 text-left hover:border-[var(--ice)] transition-colors cursor-pointer">
                <div class="flex items-center justify-between gap-1 mb-1">
                  <span class="text-xs font-semibold text-[var(--muted-foreground)]">${idx + 1}. ${esc(st.label)}</span>
                  <span class="w-2 h-2 rounded-full shrink-0" style="background-color:${st.color};"></span>
                </div>
                <div class="text-lg font-extrabold tabular-nums">${fmtLbs(st.lbs)} <span class="text-xs font-normal text-[var(--muted-foreground)]">lb</span></div>
                <div class="text-xs text-[var(--muted-foreground)] mt-0.5">${esc(st.sub)}</div>
              </button>
            `).join('')}
          </div>
        </section>

        ${(() => {
          const featuredQrId = state.passports[this.terminalSelectedQr]
            ? this.terminalSelectedQr
            : (state.passports['CAJ-26201-03'] ? 'CAJ-26201-03' : Object.keys(state.passports)[0]);
          const featuredLin = featuredQrId ? Engine.resolveFullLineage(featuredQrId) : null;
          const featuredSvg = featuredLin ? QRGen.toSVG(`SHRIMPTRACE|${featuredLin.passport.qrId}|${featuredLin.passport.opId}|${featuredLin.passport.etapaActual}`, 106) : '';
          const featuredOrigin = featuredLin && featuredLin.origins[0] ? featuredLin.origins[0] : null;
          const featuredTimeline = featuredLin ? featuredLin.timeline.slice(-5) : [];
          const quickQrOptions = Object.values(state.passports).filter(p => p.tipo === 'CAJETA' || p.tipo === 'CONTENEDOR' || p.tipo === 'REPROCESO').slice(0, 8);
          const rightTab = this.dashboardRightTab || 'qr';

          return `
            <div class="grid grid-cols-1 xl:grid-cols-3 gap-4">
              <section class="surface-card p-4 xl:col-span-2 flex flex-col justify-between">
                <div>
                  <div class="flex flex-wrap items-center justify-between gap-2 mb-3">
                    <div>
                      <h2 class="text-sm font-bold">Órdenes de Producción en Curso</h2>
                      <p class="text-xs text-[var(--muted-foreground)]">Avance porcentual, desglose por etapa y envío a facturación Acosux</p>
                    </div>
                    <div class="flex items-center gap-2">
                      <button type="button" class="btn-secondary text-xs" onclick="UI.navigate('acosux','conciliacion')">Cuadre por OP</button>
                      <button type="button" class="btn-secondary text-xs" onclick="UI.navigate('recepcion','ordenes')">Nueva Orden</button>
                    </div>
                  </div>
                  <div class="space-y-3">
                    ${k.opProgress.map(op => `
                      <div class="surface-subtle p-4 space-y-3">
                        <div class="flex flex-wrap items-center justify-between gap-2">
                          <div class="flex items-center gap-2 flex-wrap">
                            <span class="font-mono text-xs font-bold px-2 py-0.5 rounded bg-[#132533] border border-[var(--border-strong)]" style="color: #47DDF2;">${esc(op.id)}</span>
                            <span class="font-bold text-sm">${esc(op.productoTalla)} · ${fmtLbs(op.librasMeta)} lbs</span>
                            ${this.statusBadge(op.estado)}
                          </div>
                          <div class="flex items-center gap-2">
                            <span class="badge badge-neutral">Caja ${op.presentacionCajetaLbs} lbs</span>
                            <span class="badge badge-info">${esc(op.certificacionRequerida)}</span>
                            <span class="text-sm font-extrabold font-mono tabular-nums" style="color:${op.pctAvance >= 99.9 ? 'var(--success)' : 'var(--primary)'};">${fmtPct(op.pctAvance)}</span>
                          </div>
                        </div>
                        <div class="text-xs text-[var(--muted-foreground)] flex flex-wrap gap-x-3 gap-y-1">
                          <span>Cliente: <strong class="text-[var(--foreground)]">${esc(op.cliente)}</strong></span>
                          <span>Destino: <strong class="text-[var(--foreground)]">${esc(op.destino)}</strong></span>
                          <span>Meta: <strong class="text-[var(--foreground)] tabular-nums">${fmtInt(op.cajetasMeta)} cajetas</strong></span>
                        </div>
                        <div class="progress-track">
                          <div class="progress-fill" style="width:${op.pctAvance}%;background: ${op.pctAvance >= 99.9 ? 'linear-gradient(90deg, #2ECC71, #22B8CF)' : 'linear-gradient(90deg, #F06449, #F5A623)'};"></div>
                        </div>
                        <div class="grid grid-cols-3 gap-2 text-xs tabular-nums">
                          <div class="rounded-lg px-3 py-2 border border-[var(--border)] bg-[#0E1D29]">
                            <div class="text-[var(--muted-foreground)]">Recepción</div>
                            <div class="font-bold text-sm mt-0.5">${fmtLbs(op.recibidoLbs)} lb</div>
                          </div>
                          <div class="rounded-lg px-3 py-2 border border-[var(--border)] bg-[#0E1D29]">
                            <div class="text-[var(--muted-foreground)]">Empacado (${fmtInt(op.cajetasEmpacadas)} c.)</div>
                            <div class="font-bold text-sm mt-0.5" style="color: #47DDF2;">${fmtLbs(op.empacadoTotalLbs)} lb</div>
                          </div>
                          <div class="rounded-lg px-3 py-2 border border-[var(--border)] bg-[#0E1D29]">
                            <div class="text-[var(--muted-foreground)]">${op.embarcadoLbs > 0 ? 'Embarcado' : 'Cámara Frío'}</div>
                            <div class="font-bold text-sm mt-0.5" style="color:${op.embarcadoLbs > 0 ? '#4ADE80' : '#EEF4F8'};">${fmtLbs(op.embarcadoLbs > 0 ? op.embarcadoLbs : op.camaraLbs)} lb</div>
                          </div>
                        </div>
                        ${op.estado === 'EMBARCADA_ACOSUX' ? `
                          <div class="flex flex-wrap items-center justify-between gap-2 pt-2 border-t border-[var(--border)]">
                            <span class="text-xs text-[var(--muted-foreground)]">Contenedor <strong class="font-mono text-[var(--foreground)]">${esc(op.contenedorDespacho || 'Despachado')}</strong> · Cuadre Δ 0.0 lb verificado</span>
                            <button type="button" class="btn-primary text-xs py-1.5 px-3" onclick="UI.openAcosuxModal('${esc(op.id)}')">Enviar a Sistema Contable Acosux</button>
                          </div>
                        ` : op.estado === 'ENVIADO_ACOSUX' ? `
                          <div class="flex flex-wrap items-center justify-between gap-2 pt-2 border-t border-[var(--border)]">
                            <span class="text-xs text-[var(--muted-foreground)]">Comprobante <strong class="font-mono text-[var(--foreground)]">${esc(op.acosuxComprobante || '—')}</strong> · Sello <span class="font-mono">${esc(op.acosuxSelloAuditoria || '—')}</span></span>
                            <div class="flex items-center gap-1.5">
                              <button type="button" class="btn-secondary text-xs py-1 px-2.5" onclick="UI.openAcosuxModal('${esc(op.id)}')">Resumen Acosux</button>
                              <button type="button" class="btn-secondary text-xs py-1 px-2.5" onclick="UI.downloadAcosuxImport('${esc(op.id)}','xlsx')">.XLSX</button>
                            </div>
                          </div>
                        ` : ''}
                      </div>
                    `).join('')}
                  </div>
                </div>
              </section>

              <!-- Right Control Panel: Featured Live QR Passport & Silent Control Alerts -->
              <section class="surface-card p-4 flex flex-col gap-3">
                <div class="flex items-center justify-between gap-2 border-b border-[var(--border)] pb-2.5">
                  <div class="min-w-0">
                    <h2 class="text-sm font-bold truncate">${rightTab === 'qr' ? 'Pasaporte QR de Trazabilidad' : 'Control Silencioso y Alertas'}</h2>
                    <p class="text-xs text-[var(--muted-foreground)] truncate">${rightTab === 'qr' ? 'Lectura acumulativa en vivo' : 'Validaciones automáticas de planta'}</p>
                  </div>
                  <div class="flex items-center gap-1 bg-[#08131B] p-1 rounded-lg border border-[var(--border)] shrink-0">
                    <button type="button" onclick="UI.dashboardRightTab='qr'; UI.render();" class="px-2 py-1 rounded text-[11px] font-semibold cursor-pointer ${rightTab === 'qr' ? 'bg-[#162C3D] text-[var(--foreground)]' : 'text-[var(--muted-foreground)]'}">QR Vivo</button>
                    <button type="button" onclick="UI.dashboardRightTab='alertas'; UI.render();" class="px-2 py-1 rounded text-[11px] font-semibold cursor-pointer ${rightTab === 'alertas' ? 'bg-[#162C3D] text-[var(--foreground)]' : 'text-[var(--muted-foreground)]'}">Alertas (${k.alerts.length})</button>
                  </div>
                </div>

                ${rightTab === 'qr' && featuredLin ? `
                  <div class="flex items-center gap-2">
                    <select aria-label="Seleccionar pasaporte QR en vivo" class="field-select font-mono text-xs flex-1" onchange="UI.terminalSelectedQr = this.value; UI.render();">
                      ${quickQrOptions.map(q => `<option value="${esc(q.qrId)}" ${q.qrId === featuredQrId ? 'selected' : ''}>${esc(q.qrId)} · ${esc(STAGE_LABELS[q.etapaActual] || q.etapaActual)}</option>`).join('')}
                    </select>
                    <button type="button" class="btn-secondary text-xs py-1.5 px-2.5 shrink-0" onclick="UI.openPassportDrawer('${esc(featuredQrId)}')">Abrir</button>
                  </div>

                  <div class="surface-subtle p-3 flex items-start gap-3">
                    <div class="bg-white p-1.5 rounded-lg shrink-0 shadow-sm">${featuredSvg}</div>
                    <div class="min-w-0 flex-1 space-y-1 text-xs">
                      <div class="font-mono font-bold text-sm truncate" style="color: #47DDF2;">${esc(featuredLin.passport.qrId)}</div>
                      ${featuredOrigin ? `
                        <div>Origen: <strong class="text-[var(--foreground)]">Piscina ${esc(featuredOrigin.piscina)}</strong></div>
                        <div class="text-[var(--muted-foreground)] truncate">${esc(featuredOrigin.granja)}</div>
                        <div class="font-mono text-[var(--muted-foreground)]">Lote ${esc(featuredOrigin.lotId)} · ${esc(featuredOrigin.certificacion)}</div>
                      ` : ''}
                      <div class="pt-1 flex flex-wrap gap-1.5">
                        ${this.statusBadge(featuredLin.passport.estado)}
                        <span class="badge badge-info font-mono">${esc(featuredLin.totalPlantTimeLabel)}</span>
                      </div>
                    </div>
                  </div>

                  <div class="timeline-line space-y-2.5 flex-1">
                    ${featuredTimeline.map(ev => `
                      <div class="relative text-xs">
                        <span class="timeline-dot" style="top: 4px; width: 11px; height: 11px; left: 2.5px; background-color: ${STAGE_COLORS[ev.etapa] || 'var(--ice)'};"></span>
                        <div class="pl-1">
                          <div class="flex items-center justify-between gap-2">
                            <span class="font-semibold text-[var(--foreground)] truncate">${esc(ev.accion)}</span>
                            <span class="font-mono text-[11px] text-[var(--muted-foreground)] shrink-0">${fmtDateTime(ev.timestamp).slice(-5)}</span>
                          </div>
                          <div class="text-[var(--muted-foreground)] truncate">${esc(ev.ubicacion || '')} · ${fmtLbs(ev.pesoSalidaLbs)} lb${ev.temperaturaC != null ? ` · ${ev.temperaturaC}°C` : ''}</div>
                        </div>
                      </div>
                    `).join('')}
                  </div>

                  <div class="flex items-center gap-2 pt-2 border-t border-[var(--border)]">
                    <button type="button" class="btn-secondary text-xs flex-1" onclick="UI.openThermalModal('${esc(featuredQrId)}')">${ICONS.printer} Etiqueta</button>
                    <button type="button" class="btn-primary text-xs flex-1" onclick="UI.navigate('terminal')">Escanear en Planta</button>
                  </div>
                ` : `
                  <div class="space-y-2.5 flex-1">
                    ${k.alerts.length === 0 ? `<div class="surface-subtle p-4 text-xs text-[var(--muted-foreground)]">Operación nominal sin alertas pendientes.</div>` : k.alerts.map(a => `
                      <div class="surface-subtle p-3 space-y-1" style="border-left: 3px solid ${a.level === 'error' ? 'var(--error)' : a.level === 'warning' ? 'var(--warning)' : 'var(--ice)'};">
                        <div class="flex items-center justify-between gap-2">
                          <span class="text-xs font-semibold text-[var(--foreground)]">${esc(a.title)}</span>
                          <button type="button" class="text-xs font-semibold shrink-0" style="color:var(--primary);" onclick="UI.navigate('${a.module}','${a.subTab}')">Ir →</button>
                        </div>
                        <p class="text-xs text-[var(--muted-foreground)]">${esc(a.detail)}</p>
                      </div>
                    `).join('')}
                  </div>
                `}
              </section>
            </div>
          `;
        })()}

        <section class="surface-card p-4">
          <div class="flex flex-wrap items-center justify-between gap-2 mb-3">
            <div>
              <h2 class="text-sm font-bold">Últimos Eventos Acumulados en Pasaportes QR</h2>
              <p class="text-xs text-[var(--muted-foreground)]">Clic en cualquier código QR para desplegar su trazabilidad completa desde piscina</p>
            </div>
          </div>
          <div class="overflow-x-auto">
            <table class="data-table">
              <thead>
                <tr>
                  <th>Fecha / Hora</th>
                  <th>Pasaporte QR</th>
                  <th>OP</th>
                  <th>Etapa</th>
                  <th>Evento Operativo</th>
                  <th>Peso / Temp.</th>
                </tr>
              </thead>
              <tbody>
                ${recentEvents.map(ev => `
                  <tr>
                    <td class="font-mono text-xs tabular-nums text-[var(--muted-foreground)] whitespace-nowrap">${fmtDateTime(ev.timestamp)}</td>
                    <td>${this.qrChip(ev.qrId)}</td>
                    <td class="font-mono text-xs">${esc(ev.opId)}</td>
                    <td><span class="badge badge-neutral">${esc(STAGE_LABELS[ev.etapa] || ev.etapa)}</span></td>
                    <td class="font-medium text-xs">${esc(ev.accion)}</td>
                    <td class="tabular-nums text-xs whitespace-nowrap">${fmtLbs(ev.pesoSalidaLbs)} lb ${ev.temperaturaC != null ? `<span class="text-[var(--muted-foreground)]">· ${ev.temperaturaC} °C</span>` : ''}</td>
                  </tr>
                `).join('')}
              </tbody>
            </table>
          </div>
        </section>
      `;
    },

    // =======================================================================
    // MODULE 2: ÓRDENES Y RECEPCIÓN / LABORATORIO (FULL PRODUCTION WORKFLOW)
    // =======================================================================
    viewRecepcion() {
      const tab = this.subTabs.recepcion || 'ordenes';
      const pendingLots = state.receptionLots.filter(l => l.estado === 'EN_LABORATORIO');
      const allBins = Object.values(state.passports).filter(p => p.tipo === 'BIN').sort((a, b) => b.qrId.localeCompare(a.qrId));
      const filteredBins = this.binFilterLot === 'TODOS' ? allBins : allBins.filter(b => b.lotId === this.binFilterLot);
      const lotIdsWithBins = [...new Set(allBins.map(b => b.lotId).filter(Boolean))];
      const selLabLot = state.receptionLots.find(l => l.lotId === this.selectedLabLotId && l.estado === 'EN_LABORATORIO') || pendingLots[0] || null;

      return `
        <div class="flex items-center gap-1 border-b border-[var(--border)] overflow-x-auto">
          <button type="button" class="subtab-btn ${tab === 'ordenes' ? 'active' : ''}" onclick="UI.setSubTab('recepcion','ordenes')">1. Órdenes de Producción (${state.ordenesProduccion.length})</button>
          <button type="button" class="subtab-btn ${tab === 'llegada' ? 'active' : ''}" onclick="UI.setSubTab('recepcion','llegada')">2. Recepción de Pesca (${state.receptionLots.length})</button>
          <button type="button" class="subtab-btn ${tab === 'laboratorio' ? 'active' : ''}" onclick="UI.setSubTab('recepcion','laboratorio')">3. Laboratorio y Emisión de Bines (${pendingLots.length} pendientes)</button>
          <button type="button" class="subtab-btn ${tab === 'bines' ? 'active' : ''}" onclick="UI.setSubTab('recepcion','bines')">4. Inventario de Bines QR (${allBins.length})</button>
        </div>

        ${tab === 'ordenes' ? `
          <div class="grid grid-cols-1 xl:grid-cols-12 gap-5">
            <form class="surface-card p-4 xl:col-span-4 space-y-3" onsubmit="UI.submitCreateOP(event)">
              <div class="border-b border-[var(--border)] pb-2.5">
                <h2 class="text-sm font-bold">Nueva Orden de Producción (OP)</h2>
                <p class="text-xs text-[var(--muted-foreground)]">Define cliente, producto/talla, libras solicitadas y presentación de cajeta (2 lbs o 4 lbs)</p>
              </div>
              <div class="grid grid-cols-2 gap-3">
                <div>
                  <label class="field-label" for="op-id">Código OP *</label>
                  <input id="op-id" class="field-input font-mono" required value="OP-2026-${state.counters.op + 1}" />
                </div>
                <div>
                  <label class="field-label" for="op-fecha">Fecha Entrega *</label>
                  <input id="op-fecha" type="date" class="field-input" required value="2026-12-30" />
                </div>
              </div>
              <div>
                <label class="field-label" for="op-cliente">Cliente Exportación *</label>
                <input id="op-cliente" class="field-input" required placeholder="Ej. Ocean Harvest Trading Co." />
              </div>
              <div>
                <label class="field-label" for="op-destino">Puerto / Destino *</label>
                <input id="op-destino" class="field-input" required placeholder="Ej. Shanghái, China / Rotterdam, NL" />
              </div>
              <div class="grid grid-cols-2 gap-3">
                <div>
                  <label class="field-label" for="op-prod">Producto / Línea *</label>
                  <select id="op-prod" class="field-select">
                    ${LINEAS_PROCESO.map(l => `<option value="${l}">${l}</option>`).join('')}
                  </select>
                </div>
                <div>
                  <label class="field-label" for="op-talla">Talla Objetivo *</label>
                  <select id="op-talla" class="field-select">
                    ${TALLAS_CAMARON.map(t => `<option value="${t}">${t}</option>`).join('')}
                  </select>
                </div>
              </div>
              <div class="grid grid-cols-2 gap-3">
                <div>
                  <label class="field-label" for="op-meta">Libras Solicitadas *</label>
                  <input id="op-meta" type="number" min="100" step="100" class="field-input tabular-nums" required value="50000" oninput="UI.updateOPBoxPreview()" />
                </div>
                <div>
                  <label class="field-label" for="op-cajeta">Presentación Cajeta *</label>
                  <select id="op-cajeta" class="field-select" onchange="UI.updateOPBoxPreview()">
                    <option value="2">Cajeta 2 lbs</option>
                    <option value="4">Cajeta 4 lbs</option>
                  </select>
                </div>
              </div>
              <div>
                <label class="field-label" for="op-cert">Certificación Exigida *</label>
                <select id="op-cert" class="field-select">
                  <option value="ASC">ASC</option>
                  <option value="BAP 4-Star">BAP 4-Star</option>
                  <option value="GlobalG.A.P.">GlobalG.A.P.</option>
                  <option value="HACCP">HACCP</option>
                </select>
              </div>
              <div class="surface-subtle p-2.5 flex items-center justify-between text-xs">
                <span class="text-[var(--muted-foreground)]">Meta estimada de empaque:</span>
                <strong id="op-box-preview" class="tabular-nums" style="color:var(--primary);">25,000 cajetas (2 lbs)</strong>
              </div>
              <button type="submit" class="btn-primary w-full">Registrar Orden de Producción</button>
            </form>

            <div class="surface-card p-4 xl:col-span-8">
              <h2 class="text-sm font-bold mb-3">Órdenes de Producción Activas</h2>
              <div class="overflow-x-auto">
                <table class="data-table">
                  <thead>
                    <tr>
                      <th>OP</th>
                      <th>Cliente / Destino</th>
                      <th>Producto / Talla</th>
                      <th>Cajeta</th>
                      <th>Solicitado / Empacado</th>
                      <th>Avance</th>
                    </tr>
                  </thead>
                  <tbody>
                    ${Engine.computeKPIs().opProgress.map(op => `
                      <tr>
                        <td>
                          <div class="font-mono font-bold text-xs">${esc(op.id)}</div>
                          <span class="badge badge-primary mt-0.5" style="font-size:11px;padding:0 5px;">${esc(op.certificacionRequerida)}</span>
                        </td>
                        <td class="text-xs">
                          <div class="font-semibold">${esc(op.cliente)}</div>
                          <div class="text-[var(--muted-foreground)]">${esc(op.destino)} · Ent. ${fmtDate(op.fechaEntrega)}</div>
                        </td>
                        <td class="text-xs font-semibold">${esc(op.productoTalla)}</td>
                        <td><span class="badge badge-neutral">${op.presentacionCajetaLbs} lbs</span></td>
                        <td class="tabular-nums text-xs">
                          <div><strong>${fmtLbs(op.empacadoTotalLbs)}</strong> / ${fmtLbs(op.librasMeta)} lb</div>
                          <div class="text-[var(--muted-foreground)]">${fmtInt(op.cajetasEmpacadas)} / ${fmtInt(op.cajetasMeta)} cajas</div>
                        </td>
                        <td class="w-32">
                          <div class="flex items-center gap-2">
                            <div class="progress-track flex-1"><div class="progress-fill" style="width:${op.pctAvance}%;background-color:var(--primary);"></div></div>
                            <span class="text-xs font-bold tabular-nums">${fmtPct(op.pctAvance)}</span>
                          </div>
                        </td>
                      </tr>
                    `).join('')}
                  </tbody>
                </table>
              </div>
            </div>
          </div>
        ` : tab === 'llegada' ? `
          <div class="grid grid-cols-1 xl:grid-cols-12 gap-5">
            <form class="surface-card p-4 xl:col-span-5 space-y-3" onsubmit="UI.submitReceptionLot(event)">
              <div class="border-b border-[var(--border)] pb-2.5">
                <h2 class="text-sm font-bold">Registrar Llegada de Pesca (Lote de Recepción)</h2>
                <p class="text-xs text-[var(--muted-foreground)]">Registra el lote vinculado a la OP con libras remitidas vs. recibidas, gramaje y metabisulfito para evaluación de Laboratorio</p>
              </div>

              <div class="grid grid-cols-2 gap-3">
                <div>
                  <label class="field-label" for="rl-op">Orden de Producción *</label>
                  <select id="rl-op" class="field-select" required>
                    ${state.ordenesProduccion.map(o => `<option value="${esc(o.id)}">${esc(o.id)} — ${esc(o.productoTalla)} (${o.presentacionCajetaLbs} lb)</option>`).join('')}
                  </select>
                </div>
                <div>
                  <label class="field-label" for="rl-lotid">ID de Lote Único *</label>
                  <input id="rl-lotid" class="field-input font-mono uppercase" required value="EXP${state.counters.lot + 1}" />
                </div>
              </div>

              <div class="grid grid-cols-1 sm:grid-cols-2 gap-3">
                <div>
                  <label class="field-label" for="rl-granja">Camaronera / Granja *</label>
                  <input id="rl-granja" class="field-input" required value="Camaronera Santa Elena S.A." />
                </div>
                <div>
                  <label class="field-label" for="rl-inp">Código INP / SRP *</label>
                  <input id="rl-inp" class="field-input font-mono" required value="INP-SE-0412" />
                </div>
              </div>

              <div class="grid grid-cols-3 gap-3">
                <div>
                  <label class="field-label" for="rl-piscina">Piscina *</label>
                  <input id="rl-piscina" class="field-input font-mono" required value="P-19" />
                </div>
                <div>
                  <label class="field-label" for="rl-sector">Sector Cosecha *</label>
                  <input id="rl-sector" class="field-input" required value="Sector Norte" />
                </div>
                <div>
                  <label class="field-label" for="rl-guia">N.º Guía / Ficha *</label>
                  <input id="rl-guia" class="field-input font-mono" required value="GR-2026-0${state.counters.guia + 1}" />
                </div>
              </div>

              <div class="grid grid-cols-1 sm:grid-cols-3 gap-3">
                <div>
                  <label class="field-label" for="rl-cert">Certificación *</label>
                  <select id="rl-cert" class="field-select">
                    <option value="ASC">ASC</option>
                    <option value="BAP 4-Star">BAP 4-Star</option>
                    <option value="GlobalG.A.P.">GlobalG.A.P.</option>
                    <option value="HACCP">HACCP</option>
                  </select>
                </div>
                <div>
                  <label class="field-label" for="rl-certcod">N.º Certificado</label>
                  <input id="rl-certcod" class="field-input font-mono" value="ASC-EC-2024-8821" />
                </div>
                <div>
                  <label class="field-label" for="rl-certvig">Vigencia Cert. *</label>
                  <input id="rl-certvig" type="date" class="field-input" required value="2027-06-30" />
                </div>
              </div>

              <div class="grid grid-cols-2 sm:grid-cols-4 gap-3">
                <div>
                  <label class="field-label" for="rl-rem">Lbs Remitidas *</label>
                  <input id="rl-rem" type="number" step="1" min="1" class="field-input tabular-nums" required value="20300" oninput="UI.updateRecDiffPreview()" />
                </div>
                <div>
                  <label class="field-label" for="rl-rec">Lbs Recibidas *</label>
                  <input id="rl-rec" type="number" step="1" min="1" class="field-input tabular-nums" required value="20000" oninput="UI.updateRecDiffPreview()" />
                </div>
                <div>
                  <label class="field-label" for="rl-gram">Gramaje (g) *</label>
                  <input id="rl-gram" type="number" step="0.1" min="4" class="field-input tabular-nums" required value="48.2" />
                </div>
                <div>
                  <label class="field-label" for="rl-ppm">Metabisulfito PPM *</label>
                  <input id="rl-ppm" type="number" step="1" min="0" class="field-input tabular-nums" required value="44" />
                </div>
              </div>

              <div class="grid grid-cols-2 gap-3">
                <div>
                  <label class="field-label" for="rl-temp">Temp. Arribo (°C) *</label>
                  <input id="rl-temp" type="number" step="0.1" class="field-input tabular-nums" required value="2.3" />
                </div>
                <div>
                  <label class="field-label" for="rl-placa">Placa Transporte</label>
                  <input id="rl-placa" class="field-input font-mono" value="GSK-4821" />
                </div>
              </div>

              <div class="surface-subtle p-2.5 flex items-center justify-between text-xs">
                <span class="text-[var(--muted-foreground)]">Diferencia Remitido vs. Recibido (Transporte):</span>
                <strong id="rl-diff-preview" class="tabular-nums">-300 lb (1.5%)</strong>
              </div>

              <button type="submit" class="btn-primary w-full">Registrar Llegada y Enviar a Laboratorio</button>
            </form>

            <div class="surface-card p-4 xl:col-span-7">
              <h2 class="text-sm font-bold mb-3">Lotes de Pesca Registrados en Recepción</h2>
              <div class="overflow-x-auto">
                <table class="data-table">
                  <thead>
                    <tr>
                      <th>Lote / OP</th>
                      <th>Granja / Piscina / Guía</th>
                      <th>Remitidas vs Recibidas</th>
                      <th>Gramaje / SO2</th>
                      <th>Certificación</th>
                      <th>Estado / Acción</th>
                    </tr>
                  </thead>
                  <tbody>
                    ${state.receptionLots.map(l => {
                      const cv = Engine.checkCertValidity(l.certVigencia);
                      return `
                        <tr>
                          <td class="font-mono text-xs">
                            <div class="font-bold">${esc(l.lotId)}</div>
                            <div class="text-[var(--muted-foreground)]">${esc(l.opId)}</div>
                          </td>
                          <td class="text-xs">
                            <div class="font-medium">${esc(l.granja)}</div>
                            <div class="text-[var(--muted-foreground)]">Piscina <strong>${esc(l.piscina)}</strong> (${esc(l.sector)}) · <span class="font-mono">${esc(l.guiaFicha)}</span></div>
                          </td>
                          <td class="tabular-nums text-xs">
                            <div><strong>${fmtLbs(l.librasRecibidas)} lb</strong> rec.</div>
                            <div class="text-[var(--muted-foreground)]">${fmtLbs(l.librasRemitidas)} rem. (Δ ${fmtLbs(l.diferenciaTransporteLbs)})</div>
                          </td>
                          <td class="tabular-nums text-xs">
                            <div>${l.gramajeG}g</div>
                            <div style="color:${l.metabisulfitoPpm > 100 ? 'var(--error)' : 'var(--muted-foreground)'};">${l.metabisulfitoPpm} ppm SO2</div>
                          </td>
                          <td>
                            <span class="badge ${cv.status === 'VIGENTE' ? 'badge-success' : cv.status === 'POR_VENCER' ? 'badge-warning' : 'badge-error'}" style="font-size:11px;padding:1px 6px;">${esc(l.certificacion)} · ${esc(cv.label)}</span>
                          </td>
                          <td class="text-xs space-y-1">
                            <div>${this.statusBadge(l.estado)}</div>
                            ${l.estado === 'EN_LABORATORIO'
                              ? `<button type="button" class="btn-primary text-xs py-1 px-2" onclick="UI.openLabForLot('${esc(l.lotId)}')">Evaluar Lab</button>`
                              : l.estado === 'APROBADO'
                                ? `<button type="button" class="btn-secondary text-xs py-1 px-2" onclick="UI.viewBinsForLot('${esc(l.lotId)}')">Ver ${l.laboratorio.binesGeneradosIds.length} Bines</button>`
                                : `<span class="text-[var(--error)] text-xs font-medium">Bloqueado</span>`
                            }
                          </td>
                        </tr>
                      `;
                    }).join('')}
                  </tbody>
                </table>
              </div>
            </div>
          </div>
        ` : tab === 'laboratorio' ? `
          <div class="grid grid-cols-1 xl:grid-cols-12 gap-5">
            <!-- Lab Approval & Automatic Bin QR Generation Form -->
            <div class="surface-card p-4 xl:col-span-5 space-y-3">
              <div class="border-b border-[var(--border)] pb-2.5">
                <h2 class="text-sm font-bold">Dictamen de Laboratorio y Nacimiento de QR por Bin</h2>
                <p class="text-xs text-[var(--muted-foreground)]">Al aprobar un lote y definir lbs/bin (ej. 1,000 lb/bin), nace automáticamente un QR único por cada Bin con toda la trazabilidad de origen.</p>
              </div>

              ${!selLabLot ? `
                <div class="surface-subtle p-6 text-center space-y-2">
                  <div class="text-sm font-semibold">No hay lotes pendientes en cola de Laboratorio</div>
                  <p class="text-xs text-[var(--muted-foreground)]">Registre una nueva llegada de pesca para iniciar el muestreo y generar Bines QR.</p>
                  <button type="button" class="btn-primary text-xs" onclick="UI.setSubTab('recepcion','llegada')">Registrar Llegada de Pesca</button>
                </div>
              ` : (() => {
                const cv = Engine.checkCertValidity(selLabLot.certVigencia);
                return `
                  <form class="space-y-3" onsubmit="UI.submitLabEvaluation(event)">
                    <div>
                      <label class="field-label" for="lab-lot-select">Lote en Cola de Laboratorio *</label>
                      <select id="lab-lot-select" class="field-select font-mono" onchange="UI.selectLabLot(this.value)">
                        ${pendingLots.map(l => `<option value="${esc(l.lotId)}" ${l.lotId === selLabLot.lotId ? 'selected' : ''}>${esc(l.lotId)} (${esc(l.opId)}) — ${fmtLbs(l.librasRecibidas)} lb · ${esc(l.granja)}</option>`).join('')}
                      </select>
                    </div>

                    <div class="surface-subtle p-3 text-xs space-y-1">
                      <div class="flex items-center justify-between gap-2">
                        <span class="font-semibold">${esc(selLabLot.granja)} · Piscina ${esc(selLabLot.piscina)} (${esc(selLabLot.sector)})</span>
                        <span class="badge ${cv.valid ? 'badge-success' : 'badge-error'}">${esc(selLabLot.certificacion)} · ${esc(cv.label)}</span>
                      </div>
                      <div class="text-[var(--muted-foreground)]">Guía/Ficha <strong class="font-mono text-[var(--foreground)]">${esc(selLabLot.guiaFicha)}</strong> · Recibidas <strong class="text-[var(--foreground)] tabular-nums">${fmtLbs(selLabLot.librasRecibidas)} lb</strong> (Remitidas ${fmtLbs(selLabLot.librasRemitidas)} lb)</div>
                    </div>

                    <div class="grid grid-cols-2 sm:grid-cols-3 gap-3">
                      <div>
                        <label class="field-label" for="lab-gram">Gramaje Final (g) *</label>
                        <input id="lab-gram" type="number" step="0.1" min="4" class="field-input tabular-nums" required value="${selLabLot.gramajeG}" />
                      </div>
                      <div>
                        <label class="field-label" for="lab-talla">Talla Resultante *</label>
                        <select id="lab-talla" class="field-select">
                          ${TALLAS_CAMARON.map(t => `<option value="${t}" ${t === selLabLot.laboratorio.tallaResultante ? 'selected' : ''}>${t}</option>`).join('')}
                        </select>
                      </div>
                      <div>
                        <label class="field-label" for="lab-ppm">Metabisulfito (PPM) *</label>
                        <input id="lab-ppm" type="number" step="1" min="0" class="field-input tabular-nums" required value="${selLabLot.metabisulfitoPpm}" />
                      </div>
                    </div>

                    <div class="grid grid-cols-2 sm:grid-cols-4 gap-3">
                      <div>
                        <label class="field-label" for="lab-firmeza">% Firmeza *</label>
                        <input id="lab-firmeza" type="number" step="0.1" min="0" max="100" class="field-input tabular-nums" required value="96.5" />
                      </div>
                      <div>
                        <label class="field-label" for="lab-muda">% Muda *</label>
                        <input id="lab-muda" type="number" step="0.1" min="0" max="100" class="field-input tabular-nums" required value="1.8" />
                      </div>
                      <div>
                        <label class="field-label" for="lab-color">Color *</label>
                        <select id="lab-color" class="field-select">
                          <option value="A1">A1</option><option value="A2" selected>A2</option><option value="A3">A3</option><option value="A4">A4</option>
                        </select>
                      </div>
                      <div>
                        <label class="field-label" for="lab-temp">Temp. (°C) *</label>
                        <input id="lab-temp" type="number" step="0.1" class="field-input tabular-nums" required value="${selLabLot.temperaturaC}" />
                      </div>
                    </div>

                    <div class="grid grid-cols-2 gap-3">
                      <div>
                        <label class="field-label" for="lab-binweight">Peso por Bin (lbs/bin) *</label>
                        <input id="lab-binweight" type="number" step="50" min="100" class="field-input tabular-nums font-bold" required value="1000" oninput="UI.updateLabBinSplitPreview()" />
                      </div>
                      <div>
                        <label class="field-label" for="lab-analista">Analista Responsable *</label>
                        <input id="lab-analista" class="field-input" required value="Q.F. Andrea Paredes" />
                      </div>
                    </div>

                    <div id="lab-split-preview" class="surface-subtle p-3 text-xs space-y-1" style="border-left: 3px solid var(--primary);"></div>

                    <div>
                      <label class="field-label" for="lab-obs">Observaciones de Calidad</label>
                      <input id="lab-obs" class="field-input" placeholder="Ej. Apto para exportación; sin defectos de melanosis." />
                    </div>

                    <div class="grid grid-cols-2 gap-2.5 pt-1">
                      <button type="submit" name="action" value="APROBADO" class="btn-primary">Aprobar y Generar Bines QR</button>
                      <button type="button" class="btn-danger" onclick="UI.rejectLabLot('${esc(selLabLot.lotId)}')">Rechazar y Bloquear Lote</button>
                    </div>
                  </form>
                `;
              })()}
            </div>

            <!-- Lab Evaluation History -->
            <div class="surface-card p-4 xl:col-span-7">
              <h2 class="text-sm font-bold mb-3">Historial de Dictámenes de Laboratorio</h2>
              <div class="overflow-x-auto">
                <table class="data-table">
                  <thead>
                    <tr>
                      <th>Lote / OP</th>
                      <th>Libras</th>
                      <th>Gramaje / Talla</th>
                      <th>SO2 / Temp.</th>
                      <th>Bines QR Nacidos</th>
                      <th>Dictamen</th>
                    </tr>
                  </thead>
                  <tbody>
                    ${state.receptionLots.map(l => {
                      const lab = l.laboratorio;
                      return `
                        <tr>
                          <td class="font-mono text-xs"><strong>${esc(l.lotId)}</strong><div class="text-[var(--muted-foreground)]">${esc(l.opId)}</div></td>
                          <td class="tabular-nums text-xs font-semibold">${fmtLbs(l.librasRecibidas)} lb</td>
                          <td class="tabular-nums text-xs">${lab.gramajeFinalG}g · <strong>${esc(lab.tallaResultante)}</strong></td>
                          <td class="tabular-nums text-xs">
                            <span style="color:${lab.metabisulfitoFinalPpm > 100 ? 'var(--error)' : 'inherit'};">${lab.metabisulfitoFinalPpm} ppm</span> · ${lab.temperaturaFinalC} °C
                          </td>
                          <td class="text-xs">
                            ${lab.binesGeneradosIds.length
                              ? `<button type="button" class="qr-chip" onclick="UI.viewBinsForLot('${esc(l.lotId)}')">${lab.binesGeneradosIds.length} Bines (${esc(lab.binesGeneradosIds[0])}..)</button>`
                              : l.estado === 'RECHAZADO'
                                ? `<span class="text-xs" style="color:var(--error);">${esc((lab.motivoRechazo || 'Bloqueado').slice(0, 52))}</span>`
                                : `<span class="text-[var(--muted-foreground)]">Pendiente</span>`
                            }
                          </td>
                          <td>${this.statusBadge(l.estado)}</td>
                        </tr>
                      `;
                    }).join('')}
                  </tbody>
                </table>
              </div>
            </div>
          </div>
        ` : `
          <!-- Subtab 4: Inventario de Bines QR Nacidos -->
          <div class="surface-card p-4 space-y-3">
            <div class="flex flex-wrap items-center justify-between gap-2">
              <div>
                <h2 class="text-sm font-bold">Pasaportes QR de Bines Aprobados (${filteredBins.length})</h2>
                <p class="text-xs text-[var(--muted-foreground)]">Cada Bin nació con su nodo inicial completo (Piscina → Granja → Guía → Aprobación Laboratorio → Peso) y controla su saldo disponible</p>
              </div>
              <div class="flex flex-wrap items-center gap-1.5">
                <button type="button" onclick="UI.setBinFilterLot('TODOS')" class="px-2.5 py-1 rounded-md text-xs font-semibold border ${this.binFilterLot === 'TODOS' ? 'border-[var(--primary)] bg-[color-mix(in_srgb,var(--primary)_12%,transparent)] text-[var(--primary)]' : 'border-[var(--border)] text-[var(--muted-foreground)]'}">Todos (${allBins.length})</button>
                ${lotIdsWithBins.map(lid => `
                  <button type="button" onclick="UI.setBinFilterLot('${esc(lid)}')" class="px-2.5 py-1 rounded-md text-xs font-mono font-semibold border ${this.binFilterLot === lid ? 'border-[var(--primary)] bg-[color-mix(in_srgb,var(--primary)_12%,transparent)] text-[var(--primary)]' : 'border-[var(--border)] text-[var(--muted-foreground)]'}">${esc(lid)}</button>
                `).join('')}
              </div>
            </div>
            <div class="overflow-x-auto">
              <table class="data-table">
                <thead>
                  <tr>
                    <th>QR Bin</th>
                    <th>OP / Lote Origen</th>
                    <th>Granja / Piscina / Guía</th>
                    <th>Lab (g / PPM)</th>
                    <th>Inicial / Saldo Disp.</th>
                    <th>Estado</th>
                    <th>Etiqueta</th>
                  </tr>
                </thead>
                <tbody>
                  ${filteredBins.map(b => `
                    <tr>
                      <td>${this.qrChip(b.qrId)}</td>
                      <td class="font-mono text-xs"><strong>${esc(b.opId)}</strong><div class="text-[var(--muted-foreground)]">${esc(b.lotId)}</div></td>
                      <td class="text-xs">
                        <div class="font-medium">${esc(b.origen.granja)}</div>
                        <div class="text-[var(--muted-foreground)]">Piscina ${esc(b.origen.piscina)} (${esc(b.origen.sector)}) · <span class="font-mono">${esc(b.origen.guiaFicha)}</span></div>
                      </td>
                      <td class="tabular-nums text-xs">${b.laboratorio.gramajeFinalG}g (${esc(b.laboratorio.tallaResultante)}) · ${b.laboratorio.metabisulfitoFinalPpm} ppm</td>
                      <td class="tabular-nums text-xs">${fmtLbs(b.pesos.netoInicialLbs)} lb / <strong style="color:${b.pesos.disponibleLbs > 0 ? 'var(--primary)' : 'var(--muted-foreground)'};">${fmtLbs(b.pesos.disponibleLbs)} lb</strong></td>
                      <td>${this.statusBadge(b.estado)}</td>
                      <td>
                        <button type="button" class="btn-secondary text-xs py-1 px-2" onclick="UI.openThermalModal('${esc(b.qrId)}')">${ICONS.printer} Térmica</button>
                      </td>
                    </tr>
                  `).join('')}
                </tbody>
              </table>
            </div>
          </div>
        `}
      `;
    },

    // =======================================================================
    // MODULE 3: PROCESO, REPROCESO Y EMPAQUE (MULTI-BIN + CAJETAS 2/4 LBS + THERMAL LABEL)
    // =======================================================================
    viewProceso() {
      const tab = this.subTabs.proceso || 'empaque';
      const approvedBins = Object.values(state.passports).filter(p => p.tipo === 'BIN' && p.estado === 'APROBADO' && p.pesos.disponibleLbs > 0 && Engine.canEnterExportLine(p.qrId).ok);
      const activeWipAndRework = Object.values(state.passports).filter(p => (p.tipo === 'LOTE_PROCESO' || p.tipo === 'REPROCESO') && p.pesos.disponibleLbs > 0);
      const allSources = [...approvedBins, ...activeWipAndRework].sort((a, b) => a.qrId.localeCompare(b.qrId));
      const allCajetas = Object.values(state.passports).filter(p => p.tipo === 'CAJETA').sort((a, b) => b.qrId.localeCompare(a.qrId));
      const freezingLots = allCajetas.filter(p => p.etapaActual === 'CONGELACION');
      const allReworks = Object.values(state.passports).filter(p => p.tipo === 'REPROCESO').sort((a, b) => b.qrId.localeCompare(a.qrId));
      const reworkSources = Object.values(state.passports).filter(p => (p.tipo === 'LOTE_PROCESO' || p.tipo === 'CAJETA' || p.tipo === 'BIN') && p.pesos.disponibleLbs > 0 && Engine.canEnterExportLine(p.qrId).ok);

      const defaultOp = state.ordenesProduccion[0] || null;
      if (defaultOp && ![2, 4].includes(this.packCajetaLbs)) this.packCajetaLbs = defaultOp.presentacionCajetaLbs;

      return `
        <div class="flex items-center gap-1 border-b border-[var(--border)] overflow-x-auto">
          <button type="button" class="subtab-btn ${tab === 'empaque' ? 'active' : ''}" onclick="UI.setSubTab('proceso','empaque')">1. Transformación y Empaque en Cajetas (${allCajetas.length})</button>
          <button type="button" class="subtab-btn ${tab === 'reproceso' ? 'active' : ''}" onclick="UI.setSubTab('proceso','reproceso')">2. Reproceso y Merma (${allReworks.length})</button>
          <button type="button" class="subtab-btn ${tab === 'congelacion' ? 'active' : ''}" onclick="UI.setSubTab('proceso','congelacion')">3. Congelación Túnel/Salmuera (${freezingLots.length})</button>
        </div>

        ${tab === 'empaque' ? `
          <div class="grid grid-cols-1 xl:grid-cols-12 gap-5">
            <!-- Unified Multi-Bin Transformation & Finished Product Cajeta Packing Form -->
            <form class="surface-card p-4 xl:col-span-6 space-y-3.5" onsubmit="UI.submitTransformOrPack(event)">
              <div class="border-b border-[var(--border)] pb-2.5">
                <h2 class="text-sm font-bold">Transformación Multi-Bin y Empaque con Herencia Acumulativa</h2>
                <p class="text-xs text-[var(--muted-foreground)]">Combine uno o varios Bines/Lotes de distintas pescas para una OP. Calcula cajetas exactas (2 lbs o 4 lbs) y genera QR listo para etiqueta térmica.</p>
              </div>

              <!-- Destination Mode Toggle -->
              <div class="seg-toggle">
                <button type="button" class="seg-btn ${this.packMode === 'EMPAQUE_CAJETAS' ? 'active' : ''}" onclick="UI.setPackMode('EMPAQUE_CAJETAS')">Empaque Final en Cajetas / Masters (QR Térmico)</button>
                <button type="button" class="seg-btn ${this.packMode === 'LINEA_WIP' ? 'active' : ''}" onclick="UI.setPackMode('LINEA_WIP')">Paso Intermedio Línea Proceso (WIP)</button>
              </div>

              <div class="grid grid-cols-1 sm:grid-cols-2 gap-3">
                <div>
                  <label class="field-label" for="tr-op">Orden de Producción Destino *</label>
                  <select id="tr-op" class="field-select" required onchange="UI.syncOPDefaultsOnPack()">
                    ${state.ordenesProduccion.map(o => `<option value="${esc(o.id)}">${esc(o.id)} · ${esc(o.productoTalla)} (Caja ${o.presentacionCajetaLbs} lb)</option>`).join('')}
                  </select>
                </div>
                <div>
                  <label class="field-label" for="tr-qrid">ID QR Generado (Auto / Personalizado)</label>
                  <input id="tr-qrid" class="field-input font-mono" placeholder="${this.packMode === 'LINEA_WIP' ? 'Auto: QR-PRC-2026-0003' : 'Auto: CAJ-26201-04'}" />
                </div>
              </div>

              <!-- Multi-Bin / Multi-Lot Allocation Picker -->
              <div class="space-y-2">
                <div class="flex flex-wrap items-center justify-between gap-2">
                  <label class="field-label mb-0">Seleccionar Bines / Lotes Aprobados (Permite combinar distintas pescas)</label>
                  <span class="text-xs text-[var(--muted-foreground)]">${allSources.length} disponibles</span>
                </div>
                ${allSources.length === 0 ? `<div class="surface-subtle p-3 text-xs text-[var(--muted-foreground)]">No hay Bines o Lotes con saldo disponible. Apruebe un lote en Laboratorio primero.</div>` : `
                  <div class="space-y-1.5 max-h-56 overflow-y-auto pr-1">
                    ${allSources.map(src => {
                      const lin = Engine.resolveFullLineage(src.qrId);
                      const originBrief = lin.origins.map(o => `${o.granja.split(' ')[0]} ${o.piscina}`).slice(0, 2).join(', ');
                      return `
                        <div class="surface-subtle p-2 flex items-center justify-between gap-2">
                          <div class="min-w-0 flex-1">
                            <div class="flex items-center gap-1.5 flex-wrap">
                              <span class="font-mono text-xs font-bold">${esc(src.qrId)}</span>
                              <span class="badge ${src.tipo === 'BIN' ? 'badge-primary' : src.tipo === 'REPROCESO' ? 'badge-warning' : 'badge-info'}" style="font-size:11px;padding:0 5px;">${esc(src.tipo === 'LOTE_PROCESO' ? 'WIP' : src.tipo)}</span>
                              <span class="font-mono text-xs text-[var(--muted-foreground)]">${esc(src.opId)}</span>
                            </div>
                            <div class="text-xs text-[var(--muted-foreground)] truncate">${esc(originBrief || 'Planta')} · Talla ${esc(src.detalleTecnico.talla)} · Saldo: <strong class="text-[var(--foreground)] tabular-nums">${fmtLbs(src.pesos.disponibleLbs)} lb</strong></div>
                          </div>
                          <div class="flex items-center gap-1.5 shrink-0">
                            <button type="button" class="btn-secondary text-xs py-1 px-2" onclick="UI.fillAllSourceLbs('${esc(src.qrId)}', ${src.pesos.disponibleLbs})">Todo</button>
                            <input type="number" step="0.5" min="0" max="${src.pesos.disponibleLbs}" data-tr-src="${esc(src.qrId)}" data-tr-max="${src.pesos.disponibleLbs}" class="field-input text-xs tabular-nums text-right w-24" placeholder="0 lb" oninput="UI.recalcTransformPreview()" />
                          </div>
                        </div>
                      `;
                    }).join('')}
                  </div>
                `}
              </div>

              <!-- Transformation Parameters -->
              <div class="grid grid-cols-2 sm:grid-cols-4 gap-3">
                <div>
                  <label class="field-label" for="tr-linea">Línea *</label>
                  <select id="tr-linea" class="field-select">
                    ${LINEAS_PROCESO.map(l => `<option value="${l}" ${defaultOp && defaultOp.producto === l ? 'selected' : ''}>${l}</option>`).join('')}
                  </select>
                </div>
                <div>
                  <label class="field-label" for="tr-talla">Talla Final *</label>
                  <select id="tr-talla" class="field-select">
                    ${TALLAS_CAMARON.map(t => `<option value="${t}" ${defaultOp && defaultOp.tallaObjetivo === t ? 'selected' : ''}>${t}</option>`).join('')}
                  </select>
                </div>
                <div>
                  <label class="field-label" for="tr-out">Lbs Procesadas *</label>
                  <input id="tr-out" type="number" step="0.5" min="1" class="field-input tabular-nums font-bold" required placeholder="Ej. 10000" oninput="UI.recalcTransformPreview()" />
                </div>
                <div>
                  <label class="field-label" for="tr-cajeta">Caja (2 / 4 lbs) *</label>
                  <select id="tr-cajeta" class="field-select" onchange="UI.recalcTransformPreview()">
                    <option value="2" ${this.packCajetaLbs === 2 ? 'selected' : ''}>Caja 2 lbs</option>
                    <option value="4" ${this.packCajetaLbs === 4 ? 'selected' : ''}>Caja 4 lbs</option>
                  </select>
                </div>
              </div>

              <div class="grid grid-cols-1 sm:grid-cols-2 gap-3">
                <div>
                  <label class="field-label" for="tr-operario">Operario / Supervisor *</label>
                  <input id="tr-operario" class="field-input" required value="Op. E. Loor — Línea Empaque" />
                </div>
                <div>
                  <label class="field-label" for="tr-fecha">Fecha y Hora de Empaque *</label>
                  <input id="tr-fecha" type="datetime-local" class="field-input font-mono text-xs" required value="${nowLocalDatetimeInput()}" />
                </div>
              </div>

              ${this.packMode === 'EMPAQUE_CAJETAS' ? `
                <div class="grid grid-cols-1 sm:grid-cols-3 gap-3">
                  <div>
                    <label class="field-label" for="tr-metodo">Congelación *</label>
                    <select id="tr-metodo" class="field-select" onchange="UI.syncTransformFreezeEquip()">
                      <option value="TUNEL">Túnel Aire Forzado / IQF</option>
                      <option value="SALMUERA">Salmuera Continua</option>
                    </select>
                  </div>
                  <div>
                    <label class="field-label" for="tr-equipo">Equipo *</label>
                    <select id="tr-equipo" class="field-select">
                      <option value="Túnel Aire Forzado #1">Túnel Aire Forzado #1 (-29 °C)</option>
                      <option value="Túnel Aire Forzado #2">Túnel Aire Forzado #2 (-28 °C)</option>
                      <option value="Túnel IQF Espiral #3">Túnel IQF Espiral #3 (-32 °C)</option>
                    </select>
                  </div>
                  <div>
                    <label class="field-label" for="tr-glaseo">% Glaseo</label>
                    <input id="tr-glaseo" type="number" min="0" max="30" class="field-input tabular-nums" value="10" />
                  </div>
                </div>
              ` : ''}

              <!-- Live Mass Balance & Exact Cajetas Calculator -->
              <div id="tr-calc-panel" class="surface-subtle p-3 grid grid-cols-2 sm:grid-cols-4 gap-2 text-xs text-center" style="border-left: 3px solid var(--primary);">
                <div><div class="text-[var(--muted-foreground)]">Entrada Bines</div><strong id="tr-prev-in" class="tabular-nums text-sm">0 lb</strong></div>
                <div><div class="text-[var(--muted-foreground)]">Rend. / Merma</div><strong id="tr-prev-yield" class="tabular-nums text-sm">—</strong></div>
                <div><div class="text-[var(--muted-foreground)]">Cajetas Exactas</div><strong id="tr-prev-boxes" class="tabular-nums text-sm" style="color:var(--primary);">0 cajas</strong></div>
                <div><div class="text-[var(--muted-foreground)]">Masters (×10)</div><strong id="tr-prev-masters" class="tabular-nums text-sm">0</strong></div>
              </div>

              <button type="submit" class="btn-primary w-full" ${allSources.length === 0 ? 'disabled' : ''}>
                ${this.packMode === 'EMPAQUE_CAJETAS' ? 'Generar QR de Producto Terminado (Heredado) y Etiqueta Térmica' : 'Registrar Lote en Línea de Proceso (WIP)'}
              </button>
            </form>

            <!-- Right Column: Generated Finished Product Cajetas & WIP Lots -->
            <div class="xl:col-span-6 space-y-4">
              <div class="surface-card p-4">
                <div class="flex items-center justify-between gap-2 mb-3">
                  <div>
                    <h2 class="text-sm font-bold">QR de Cajetas / Producto Terminado (Historia Heredada)</h2>
                    <p class="text-xs text-[var(--muted-foreground)]">Cada QR acumula Bines, Piscinas, Laboratorio y Transformación listo para etiqueta térmica</p>
                  </div>
                </div>
                <div class="overflow-x-auto">
                  <table class="data-table">
                    <thead>
                      <tr>
                        <th>QR Cajetas</th>
                        <th>Línea / OP</th>
                        <th>Cajas / Peso</th>
                        <th>Antecesores</th>
                        <th>Etapa</th>
                        <th>Etiqueta</th>
                      </tr>
                    </thead>
                    <tbody>
                      ${allCajetas.map(c => `
                        <tr>
                          <td>${this.qrChip(c.qrId)}</td>
                          <td class="text-xs">
                            <div class="font-semibold">${esc(c.detalleTecnico.linea)} ${esc(c.detalleTecnico.talla)}</div>
                            <div class="font-mono text-[var(--muted-foreground)]">${esc(c.opId)}</div>
                          </td>
                          <td class="tabular-nums text-xs">
                            <strong>${fmtInt(c.detalleTecnico.cajetasCantidad)} cajas</strong> (${c.detalleTecnico.cajetaLbs} lb)
                            <div class="text-[var(--muted-foreground)]">${fmtLbs(c.pesos.netoInicialLbs)} lb netas</div>
                          </td>
                          <td class="text-xs text-[var(--muted-foreground)]">${(c.parentLinks || []).length} fuente(s)</td>
                          <td>${this.statusBadge(c.estado)}</td>
                          <td>
                            <button type="button" class="btn-secondary text-xs py-1 px-2" onclick="UI.openThermalModal('${esc(c.qrId)}')">${ICONS.printer} Térmica</button>
                          </td>
                        </tr>
                      `).join('')}
                    </tbody>
                  </table>
                </div>
              </div>

              <div class="surface-card p-4">
                <h2 class="text-sm font-bold mb-2.5">Lotes en Línea de Proceso (WIP Activo)</h2>
                <div class="overflow-x-auto">
                  <table class="data-table">
                    <thead>
                      <tr>
                        <th>QR WIP</th>
                        <th>Línea / OP</th>
                        <th>Rend. / Merma</th>
                        <th>Saldo Disp.</th>
                      </tr>
                    </thead>
                    <tbody>
                      ${activeWipAndRework.length === 0 ? `<tr><td colspan="4" class="text-center text-xs text-[var(--muted-foreground)] py-4">Sin lotes WIP pendientes de empaque.</td></tr>` : activeWipAndRework.map(w => `
                        <tr>
                          <td>${this.qrChip(w.qrId)}</td>
                          <td class="text-xs"><strong>${esc(w.detalleTecnico.linea)} ${esc(w.detalleTecnico.talla)}</strong> · <span class="font-mono text-[var(--muted-foreground)]">${esc(w.opId)}</span></td>
                          <td class="tabular-nums text-xs">${fmtPct(w.pesos.rendimientoPct)} <span class="text-[var(--muted-foreground)]">(Merma ${fmtLbs(w.pesos.mermaLbs)} lb)</span></td>
                          <td class="tabular-nums font-bold text-xs" style="color:var(--primary);">${fmtLbs(w.pesos.disponibleLbs)} lb</td>
                        </tr>
                      `).join('')}
                    </tbody>
                  </table>
                </div>
              </div>
            </div>
          </div>
        ` : tab === 'reproceso' ? `
          <div class="grid grid-cols-1 xl:grid-cols-12 gap-5">
            <form class="surface-card p-4 xl:col-span-5 space-y-3" onsubmit="UI.submitReworkLot(event)">
              <div class="border-b border-[var(--border)] pb-2.5">
                <h2 class="text-sm font-bold">Registrar Reproceso de Lote Previo</h2>
                <p class="text-xs text-[var(--muted-foreground)]">Registra motivo técnico, libras recuperadas y merma exacta descontando saldo del lote origen sin perder trazabilidad de piscina</p>
              </div>
              <div>
                <label class="field-label" for="rep-src">Lote Previo a Reprocesar *</label>
                <select id="rep-src" class="field-select font-mono" required onchange="UI.recalcReworkPreview()">
                  ${reworkSources.length ? reworkSources.map(l => `<option value="${esc(l.qrId)}" data-max="${l.pesos.disponibleLbs}">${esc(l.qrId)} [${esc(l.tipo)}] (${esc(l.opId)}) — Disp: ${fmtLbs(l.pesos.disponibleLbs)} lb</option>`).join('') : '<option value="">Sin lotes con saldo disponible</option>'}
                </select>
              </div>
              <div class="grid grid-cols-2 gap-3">
                <div>
                  <label class="field-label" for="rep-in">Libras Ingresadas *</label>
                  <input id="rep-in" type="number" step="0.5" min="1" class="field-input tabular-nums" required value="200" oninput="UI.recalcReworkPreview()" />
                </div>
                <div>
                  <label class="field-label" for="rep-out">Libras Recuperadas *</label>
                  <input id="rep-out" type="number" step="0.5" min="1" class="field-input tabular-nums" required value="186" oninput="UI.recalcReworkPreview()" />
                </div>
              </div>
              <div class="grid grid-cols-2 gap-3">
                <div>
                  <label class="field-label" for="rep-linea">Línea Destino *</label>
                  <select id="rep-linea" class="field-select">
                    ${LINEAS_PROCESO.map(l => `<option value="${l}" ${l === 'Cola' ? 'selected' : ''}>${l}</option>`).join('')}
                  </select>
                </div>
                <div>
                  <label class="field-label" for="rep-talla">Talla Resultante *</label>
                  <select id="rep-talla" class="field-select">
                    ${TALLAS_CAMARON.map(t => `<option value="${t}" ${t === '41/50' ? 'selected' : ''}>${t}</option>`).join('')}
                  </select>
                </div>
              </div>
              <div>
                <label class="field-label" for="rep-motivo">Motivo del Reproceso *</label>
                <select id="rep-motivo" class="field-select">
                  <option value="Reclasificación de talla / uniformidad">Reclasificación de talla / uniformidad</option>
                  <option value="Recuperación de quebrado / desprendimiento de cabeza">Recuperación de quebrado / desprendimiento de cabeza</option>
                  <option value="Re-desvenado y limpieza manual">Re-desvenado y limpieza manual</option>
                  <option value="Corrección de glaseo o empaque dañado">Corrección de glaseo o empaque dañado</option>
                </select>
              </div>
              <div>
                <label class="field-label" for="rep-op">Operario Responsable *</label>
                <input id="rep-op" class="field-input" required value="Sup. P. Castro" />
              </div>
              <div class="surface-subtle p-2.5 grid grid-cols-2 gap-2 text-xs text-center">
                <div><div class="text-[var(--muted-foreground)]">% Recuperación</div><strong id="rep-prev-rec" class="tabular-nums" style="color:var(--success);">93.0%</strong></div>
                <div><div class="text-[var(--muted-foreground)]">Merma Exacta</div><strong id="rep-prev-merma" class="tabular-nums" style="color:var(--warning);">14 lb (7.0%)</strong></div>
              </div>
              <button type="submit" class="btn-primary w-full" ${reworkSources.length === 0 ? 'disabled' : ''}>Registrar Reproceso y Generar QR</button>
            </form>

            <div class="surface-card p-4 xl:col-span-7">
              <h2 class="text-sm font-bold mb-3">Historial de Reprocesos y Mermas Exactas</h2>
              <div class="overflow-x-auto">
                <table class="data-table">
                  <thead>
                    <tr>
                      <th>QR Reproceso</th>
                      <th>Lote Origen</th>
                      <th>Motivo</th>
                      <th>Entrada → Recup.</th>
                      <th>Merma Exacta</th>
                      <th>Saldo Disp.</th>
                    </tr>
                  </thead>
                  <tbody>
                    ${allReworks.map(r => `
                      <tr>
                        <td>${this.qrChip(r.qrId)}</td>
                        <td>${(r.parentLinks || []).map(l => this.qrChip(l.qrId)).join(' ')}</td>
                        <td class="text-xs">${esc(r.detalleTecnico.motivoReproceso)}</td>
                        <td class="tabular-nums text-xs">${fmtLbs(r.pesos.brutoLbs)} → <strong>${fmtLbs(r.pesos.netoInicialLbs)} lb</strong> (${fmtPct(r.pesos.rendimientoPct)})</td>
                        <td class="tabular-nums text-xs font-semibold" style="color:var(--warning);">${fmtLbs(r.pesos.mermaLbs)} lb</td>
                        <td class="tabular-nums font-bold text-xs">${fmtLbs(r.pesos.disponibleLbs)} lb</td>
                      </tr>
                    `).join('')}
                  </tbody>
                </table>
              </div>
            </div>
          </div>
        ` : `
          <!-- Subtab 3: Freezing Monitor (Túneles vs Salmuera) -->
          <div class="surface-card p-4 space-y-4">
            <div class="flex flex-wrap items-center justify-between gap-2">
              <div>
                <h2 class="text-sm font-bold">Monitor Activo de Congelación (Túneles vs. Salmuera)</h2>
                <p class="text-xs text-[var(--muted-foreground)]">Al completar -18 °C al núcleo, transfiera las cajetas a Cámara de Frío acumulando el evento en su Pasaporte QR</p>
              </div>
            </div>
            ${freezingLots.length === 0 ? `<div class="surface-subtle p-6 text-center text-xs text-[var(--muted-foreground)]">No hay tandas en congelación en este momento.</div>` : `
              <div class="space-y-3">
                ${freezingLots.map(f => {
                  const isSalm = f.detalleTecnico.metodoCongelacion === 'SALMUERA';
                  const lin = Engine.resolveFullLineage(f.qrId);
                  return `
                    <div class="surface-subtle p-3.5 space-y-3">
                      <div class="flex flex-wrap items-center justify-between gap-2">
                        <div class="flex items-center gap-2 flex-wrap">
                          ${this.qrChip(f.qrId)}
                          <span class="badge ${isSalm ? 'badge-warning' : 'badge-info'}">${isSalm ? 'Salmuera' : 'Túnel / IQF'}</span>
                          <span class="font-semibold text-xs">${esc(f.detalleTecnico.equipoCongelacion)}</span>
                          <button type="button" class="btn-secondary text-xs py-1 px-2" onclick="UI.openThermalModal('${esc(f.qrId)}')">${ICONS.printer} Etiqueta Térmica</button>
                        </div>
                        <span class="text-sm font-bold tabular-nums">${fmtLbs(f.pesos.netoInicialLbs)} lb <span class="text-xs font-normal text-[var(--muted-foreground)]">(${fmtInt(f.detalleTecnico.cajetasCantidad)} cajas de ${f.detalleTecnico.cajetaLbs} lb)</span></span>
                      </div>
                      <div class="text-xs text-[var(--muted-foreground)] flex flex-wrap gap-x-4 gap-y-1">
                        <span>OP: <strong class="font-mono text-[var(--foreground)]">${esc(f.opId)}</strong></span>
                        <span>Producto: <strong class="text-[var(--foreground)]">${esc(f.detalleTecnico.presentacion)}</strong></span>
                        <span>Orígenes heredados: <strong class="text-[var(--foreground)]">${lin.origins.map(o => `${o.granja.split(' ')[0]} ${o.piscina}`).join(', ') || 'Directo'}</strong></span>
                      </div>
                      <div class="grid grid-cols-1 sm:grid-cols-4 gap-2 pt-2 border-t border-[var(--border)]">
                        <select id="frz-cam-${esc(f.qrId)}" class="field-select text-xs">
                          <option value="Cámara 1 (-19.5 °C)">Cámara 1 (-19.5 °C)</option>
                          <option value="Cámara 2 (-20.2 °C)">Cámara 2 (-20.2 °C)</option>
                          <option value="Cámara 3 (-18.8 °C)">Cámara 3 (-18.8 °C)</option>
                        </select>
                        <input id="frz-rack-${esc(f.qrId)}" class="field-input text-xs font-mono" value="C1-R03-A1" />
                        <input id="frz-temp-${esc(f.qrId)}" type="number" step="0.1" class="field-input text-xs tabular-nums" value="-19.2" />
                        <button type="button" class="btn-primary text-xs py-1.5" onclick="UI.finishFreezing('${esc(f.qrId)}')">Pasar a Cámara Frío</button>
                      </div>
                    </div>
                  `;
                }).join('')}
              </div>
            `}
          </div>
        `}
      `;
    },

    // =======================================================================
    // MODULE 4: TERMINAL MÓVIL / ESCÁNER QR (ACUMULACIÓN PROGRESIVA POR ESTACIÓN)
    // =======================================================================
    viewTerminal() {
      const allPassports = Object.values(state.passports);
      const selId = state.passports[this.terminalSelectedQr] ? this.terminalSelectedQr : (allPassports[0]?.qrId || null);
      const lineage = selId ? Engine.resolveFullLineage(selId) : null;
      const stMeta = PLANT_STATIONS.find(s => s.id === this.terminalStation) || PLANT_STATIONS[0];
      const openContainers = allPassports.filter(p => p.tipo === 'CONTENEDOR' && p.estado !== 'DESPACHADO');

      const qSearch = (this.terminalQuickSearch || '').trim().toUpperCase();
      const filterQuick = (list) => !qSearch ? list : list.filter(item =>
        item.qrId.toUpperCase().includes(qSearch) ||
        (item.opId || '').toUpperCase().includes(qSearch) ||
        (item.detalleTecnico?.ubicacionRack || '').toUpperCase().includes(qSearch)
      );

      const grouped = [
        { title: 'Cajetas / Masters (Congelación y Cámara)', items: filterQuick(allPassports.filter(p => p.tipo === 'CAJETA')) },
        { title: 'Contenedores Reefer', items: filterQuick(allPassports.filter(p => p.tipo === 'CONTENEDOR')) },
        { title: 'Lotes en Proceso y Reproceso', items: filterQuick(allPassports.filter(p => p.tipo === 'LOTE_PROCESO' || p.tipo === 'REPROCESO')) },
        { title: 'Bines Aprobados (Recepción/Lab)', items: filterQuick(allPassports.filter(p => p.tipo === 'BIN')).slice(0, 14) }
      ];

      return `
        <!-- STATION SELECTOR BAR (5 PLANT STATIONS + OPERATOR) -->
        <section class="surface-card p-4 space-y-3">
          <div class="flex flex-wrap items-center justify-between gap-3">
            <div>
              <h2 class="text-sm font-bold">Estación Activa de Planta y Acumulación Progresiva QR</h2>
              <p class="text-xs text-[var(--muted-foreground)]">Cada escaneo anexa un evento cronológico inmutable con estación, fecha/hora, operario y ubicación física</p>
            </div>
            <div class="flex items-center gap-2 w-full sm:w-auto">
              <label class="text-xs font-semibold text-[var(--muted-foreground)] shrink-0" for="term-operario">Operario:</label>
              <input id="term-operario" class="field-input text-xs sm:w-64" value="${esc(this.terminalOperator)}" oninput="UI.terminalOperator = this.value" />
            </div>
          </div>

          <div class="grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-5 gap-2">
            ${PLANT_STATIONS.map(st => `
              <button type="button" onclick="UI.setTerminalStation('${st.id}')" class="p-2.5 rounded-lg border text-left transition-colors cursor-pointer ${this.terminalStation === st.id ? 'border-[var(--primary)] bg-[color-mix(in_srgb,var(--primary)_11%,transparent)]' : 'border-[var(--border)] bg-[var(--background)] hover:bg-[color-mix(in_srgb,var(--foreground)_4%,transparent)]'}">
                <div class="flex items-center justify-between gap-1 mb-0.5">
                  <span class="font-mono text-xs font-bold ${this.terminalStation === st.id ? 'text-[var(--primary)]' : ''}">${esc(st.code)}</span>
                  ${this.terminalStation === st.id ? '<span class="w-2 h-2 rounded-full" style="background-color:var(--primary);"></span>' : ''}
                </div>
                <div class="text-xs font-semibold leading-snug">${esc(st.short)}</div>
              </button>
            `).join('')}
          </div>
        </section>

        <div class="grid grid-cols-1 xl:grid-cols-12 gap-5">
          <!-- Left Column: Station Scan Form + Camera + Quick-Scan Selector -->
          <div class="xl:col-span-4 space-y-4">
            <form class="surface-card p-4 space-y-3" onsubmit="UI.submitStationScan(event)">
              <div class="flex items-center justify-between gap-2 pb-2 border-b border-[var(--border)]">
                <span class="text-xs font-bold">${esc(stMeta.label)}</span>
                <span class="badge badge-success">Listo</span>
              </div>

              <!-- Dynamic Context Fields per Selected Station -->
              ${this.terminalStation === 'EST_1' ? `
                <div class="grid grid-cols-3 gap-2">
                  <div class="col-span-2">
                    <label class="field-label" for="st-ubic">Línea / Mesa de Proceso *</label>
                    <select id="st-ubic" class="field-select text-xs">
                      <option value="Línea Descabezado #1">Línea Descabezado #1</option>
                      <option value="Línea Descabezado #2">Línea Descabezado #2</option>
                      <option value="Línea Clasificación Entero #1">Línea Clasificación Entero #1</option>
                      <option value="Línea IQF / Valor Agregado">Línea IQF / Valor Agregado</option>
                    </select>
                  </div>
                  <div>
                    <label class="field-label" for="st-temp">Temp. °C</label>
                    <input id="st-temp" type="number" step="0.1" class="field-input text-xs tabular-nums" value="3.0" />
                  </div>
                </div>
              ` : this.terminalStation === 'EST_2A' ? `
                <div class="grid grid-cols-3 gap-2">
                  <div class="col-span-2">
                    <label class="field-label" for="st-equipo">Túnel de Congelación *</label>
                    <select id="st-equipo" class="field-select text-xs">
                      <option value="Túnel Aire Forzado #1">Túnel Aire Forzado #1 (-29 °C)</option>
                      <option value="Túnel Aire Forzado #2">Túnel Aire Forzado #2 (-28 °C)</option>
                      <option value="Túnel IQF Espiral #3">Túnel IQF Espiral #3 (-32 °C)</option>
                    </select>
                  </div>
                  <div>
                    <label class="field-label" for="st-temp">Temp. °C</label>
                    <input id="st-temp" type="number" step="0.1" class="field-input text-xs tabular-nums" value="-29.0" />
                  </div>
                </div>
              ` : this.terminalStation === 'EST_2B' ? `
                <div class="grid grid-cols-3 gap-2">
                  <div class="col-span-2">
                    <label class="field-label" for="st-equipo">Máquina de Salmuera *</label>
                    <select id="st-equipo" class="field-select text-xs">
                      <option value="Máquina de Salmuera #1">Máquina de Salmuera #1 (-15 °C)</option>
                      <option value="Máquina de Salmuera #2">Máquina de Salmuera #2 (-15 °C)</option>
                    </select>
                  </div>
                  <div>
                    <label class="field-label" for="st-temp">Temp. °C</label>
                    <input id="st-temp" type="number" step="0.1" class="field-input text-xs tabular-nums" value="-15.0" />
                  </div>
                </div>
              ` : this.terminalStation === 'EST_3' ? `
                <div class="surface-subtle p-2.5 space-y-2" style="border-left: 3px solid var(--primary);">
                  <div class="text-xs font-semibold text-[var(--foreground)]">Ubicación Física Obligatoria en Cámara de Frío</div>
                  <div class="grid grid-cols-2 gap-2">
                    <div>
                      <label class="field-label" for="st-camara">Cámara *</label>
                      <select id="st-camara" class="field-select text-xs" required>
                        <option value="Cámara 1">Cámara 1 (-19.5 °C)</option>
                        <option value="Cámara 2" selected>Cámara 2 (-20.2 °C)</option>
                        <option value="Cámara 3">Cámara 3 (-18.8 °C)</option>
                      </select>
                    </div>
                    <div>
                      <label class="field-label" for="st-estante">Rack / Estante *</label>
                      <input id="st-estante" class="field-input text-xs font-mono uppercase" required value="Estante B3" placeholder="Ej. Estante B3" />
                    </div>
                  </div>
                  <div>
                    <label class="field-label" for="st-temp">Temp. Núcleo (°C — máx. -16 °C) *</label>
                    <input id="st-temp" type="number" step="0.1" class="field-input text-xs tabular-nums" required value="-19.6" />
                  </div>
                </div>
              ` : `
                <div class="surface-subtle p-2.5 space-y-2" style="border-left: 3px solid var(--success);">
                  <div class="text-xs font-semibold text-[var(--foreground)]">Baja de Inventario — Embarque a Contenedor Reefer</div>
                  <div>
                    <label class="field-label" for="st-cnt">Contenedor Destino *</label>
                    <select id="st-cnt" class="field-select text-xs font-mono">
                      ${openContainers.length
                        ? openContainers.map(c => `<option value="${esc(c.qrId)}">${esc(c.detalleTecnico.contenedorNum)} (${esc(c.opId)} · ${fmtLbs(c.pesos.netoInicialLbs)} lb)</option>`).join('')
                        : '<option value="">Abra un Contenedor en Módulo 5</option>'
                      }
                    </select>
                  </div>
                  <input type="hidden" id="st-temp" value="-20.0" />
                </div>
              `}

              <div class="scan-reticle p-3 space-y-2">
                <label class="field-label" for="term-qr-input">Escanear Código QR (Pistola / Teclado / Cámara)</label>
                <input id="term-qr-input" class="field-input font-mono text-xs" placeholder="Ej. CAJ-26201-03, BIN-EXP26501-01..." value="${esc(selId || '')}" autocomplete="off" />
                <input id="st-notas" class="field-input text-xs" placeholder="Observación opcional del evento..." />
                <div class="grid grid-cols-2 gap-2 pt-1">
                  <button type="submit" class="btn-primary text-xs">Registrar en ${esc(stMeta.code)}</button>
                  <button type="button" class="btn-secondary text-xs" onclick="UI.inspectTypedQR()">Solo Consultar</button>
                </div>
              </div>

              <div class="flex items-center gap-2">
                <button type="button" class="btn-secondary text-xs flex-1" onclick="UI.startCameraScanner()">
                  <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M14.5 4h-5L7 7H4a2 2 0 0 0-2 2v9a2 2 0 0 0 2 2h16a2 2 0 0 0 2-2V9a2 2 0 0 0-2-2h-3l-2.5-3z"/><circle cx="12" cy="13" r="3"/></svg>
                  Cámara Web
                </button>
                ${selId ? `<button type="button" class="btn-secondary text-xs flex-1" onclick="UI.openThermalModal('${esc(selId)}')">${ICONS.printer} Etiqueta Térmica</button>` : ''}
              </div>

              <div id="camera-box" class="hidden surface-subtle p-2 space-y-2">
                <video id="camera-video" class="w-full rounded-md" autoplay playsinline muted></video>
                <button type="button" class="btn-secondary text-xs w-full" onclick="UI.stopCamera()">Detener Cámara</button>
              </div>
            </form>

            <!-- Quick-Scan Selector for All Generated QRs -->
            <div class="surface-card p-4 space-y-3">
              <div class="flex items-center justify-between gap-2">
                <div>
                  <h3 class="text-xs font-bold uppercase tracking-wide text-[var(--muted-foreground)]">Escaneo Rápido — QRs en Planta</h3>
                  <p class="text-xs text-[var(--muted-foreground)]">Escanee directo en <strong>${esc(stMeta.code)}</strong> o consulte el expediente</p>
                </div>
              </div>
              <input class="field-input text-xs font-mono" placeholder="Filtrar QR, OP o estante..." value="${esc(this.terminalQuickSearch)}" oninput="UI.terminalQuickSearch = this.value; UI.render();" />
              <div class="space-y-3 max-h-[360px] overflow-y-auto pr-1">
                ${grouped.map(g => g.items.length ? `
                  <div class="space-y-1.5">
                    <div class="text-xs font-semibold text-[var(--muted-foreground)]">${esc(g.title)}</div>
                    ${g.items.map(item => `
                      <div class="p-2 rounded-lg border text-xs flex items-center justify-between gap-2 ${item.qrId === selId ? 'border-[var(--primary)] bg-[color-mix(in_srgb,var(--primary)_8%,transparent)]' : 'border-[var(--border)]'}">
                        <button type="button" onclick="UI.selectTerminalQR('${esc(item.qrId)}')" class="min-w-0 flex-1 text-left cursor-pointer">
                          <div class="font-mono font-bold truncate">${esc(item.qrId)}</div>
                          <div class="text-[var(--muted-foreground)] truncate">${esc(item.opId)} · ${esc(STAGE_LABELS[item.etapaActual] || item.etapaActual)}${item.detalleTecnico?.ubicacionRack ? ` · ${esc(item.detalleTecnico.camara)} ${esc(item.detalleTecnico.ubicacionRack)}` : ''}</div>
                        </button>
                        <button type="button" class="btn-primary text-xs py-1 px-2 shrink-0" title="Escanear y registrar en ${esc(stMeta.code)}" onclick="UI.quickScanInStation('${esc(item.qrId)}')">Escanear</button>
                      </div>
                    `).join('')}
                  </div>
                ` : '').join('')}
              </div>
            </div>
          </div>

          <!-- Right Column: Tarjeta de Trazabilidad Completa Acumulada -->
          <div class="xl:col-span-8 space-y-4">
            ${lineage ? this.renderPassportCardHTML(lineage, false) : `<div class="surface-card p-8 text-center text-sm text-[var(--muted-foreground)]">Escanee un código QR para desplegar su Tarjeta de Trazabilidad Completa Acumulada.</div>`}
          </div>
        </div>
      `;
    },

    // =======================================================================
    // MODULE 5: CÁMARA DE FRÍO Y EMBARQUES (4 FILTROS + ALERTA 100% OP + DESPACHO QR)
    // =======================================================================
    viewFrio() {
      const tab = this.subTabs.frio || 'inventario';
      const k = Engine.computeKPIs();
      const coldStock = Object.values(state.passports).filter(p => p.tipo === 'CAJETA' && p.etapaActual === 'CAMARA_FRIO' && p.pesos.disponibleLbs > 0);
      const containers = Object.values(state.passports).filter(p => p.tipo === 'CONTENEDOR').sort((a, b) => b.qrId.localeCompare(a.qrId));
      const openContainers = containers.filter(c => c.estado !== 'DESPACHADO');

      // Precompute lineage metadata for filtering by Origin Lot
      const enrichedStock = coldStock.map(c => {
        const lin = Engine.resolveFullLineage(c.qrId);
        return { passport: c, lineage: lin, originLots: lin.originLotIds, certs: [...new Set(lin.certChecks.map(x => x.certificacion))] };
      });

      const availableOriginLots = [...new Set(enrichedStock.flatMap(x => x.originLots))];
      const estanteSearch = (this.frioFilterEstante || '').trim().toUpperCase();

      // Apply all 4 live filters: Cámara/Estante, OP, Talla, Lote de Origen
      const filteredStock = enrichedStock.filter(({ passport: c, originLots }) => {
        if (this.frioFilterCamara !== 'TODAS' && !(c.detalleTecnico.camara || '').startsWith(this.frioFilterCamara)) return false;
        if (estanteSearch && !(c.detalleTecnico.ubicacionRack || '').toUpperCase().includes(estanteSearch) && !(c.detalleTecnico.camara || '').toUpperCase().includes(estanteSearch)) return false;
        if (this.frioFilterOp !== 'TODAS' && c.opId !== this.frioFilterOp) return false;
        if (this.frioFilterTalla !== 'TODAS' && c.detalleTecnico.talla !== this.frioFilterTalla) return false;
        if (this.frioFilterLot !== 'TODOS' && !originLots.includes(this.frioFilterLot)) return false;
        return true;
      });

      const chambers = ['Cámara 1', 'Cámara 2', 'Cámara 3'].map(name => {
        const items = coldStock.filter(c => (c.detalleTecnico.camara || '').startsWith(name));
        const lbs = items.reduce((s, x) => s + x.pesos.disponibleLbs, 0);
        const cajetas = items.reduce((s, x) => s + (x.detalleTecnico.cajetasCantidad || 0), 0);
        const pct = Math.min(100, Math.round((lbs / 12000) * 100));
        return { name, lbs, cajetas, count: items.length, pct };
      });

      const activeContainer = openContainers.find(c => c.qrId === this.dispatchActiveContainerQr) || openContainers[0] || null;
      const completedAlerts = k.completedOps100 || [];

      return `
        <!-- VISUAL ALERT BANNER: OPs THAT REACHED 100% OF REQUESTED LBS ACROSS CONTRIBUTING LOTS -->
        ${completedAlerts.length ? `
          <div class="space-y-2.5">
            ${completedAlerts.map(op => `
              <div class="surface-card p-4 flex flex-col md:flex-row md:items-center justify-between gap-3" style="border-left: 4px solid ${op.estado === 'EMBARCADA_ACOSUX' ? 'var(--warning)' : 'var(--success)'}; background-color: color-mix(in srgb, ${op.estado === 'EMBARCADA_ACOSUX' ? 'var(--warning)' : 'var(--success)'} 7%, var(--card));">
                <div class="space-y-1">
                  <div class="flex flex-wrap items-center gap-2">
                    ${op.estado === 'ENVIADO_ACOSUX'
                      ? this.statusBadge('ENVIADO_ACOSUX')
                      : op.estado === 'EMBARCADA_ACOSUX'
                        ? this.statusBadge('EMBARCADA_ACOSUX')
                        : '<span class="badge badge-success">100% Completada en Planta</span>'}
                    <span class="font-mono font-bold text-sm">${esc(op.id)}</span>
                    <span class="font-semibold text-sm">${esc(op.cliente)}</span>
                    <span class="text-xs text-[var(--muted-foreground)]">· ${esc(op.destino)}</span>
                  </div>
                  <p class="text-xs text-[var(--muted-foreground)]">
                    Cumplió <strong class="text-[var(--foreground)] tabular-nums">${fmtLbs(op.empacadoTotalLbs)} / ${fmtLbs(op.librasMeta)} lbs (${fmtPct(op.pctAvance)})</strong>
                    con <strong>${op.contributingLots.length} lote(s) aportante(s):</strong>
                    <span class="font-mono text-[var(--foreground)]">${esc(op.contributingLots.join(' + '))}</span>
                    ${op.camaraLbs > 0 ? ` · <strong style="color:var(--primary);">${fmtLbs(op.camaraLbs)} lb disponibles en Cámara de Frío</strong>` : ''}
                    ${op.acosuxComprobante ? ` · Comprobante <strong class="font-mono text-[var(--foreground)]">${esc(op.acosuxComprobante)}</strong>` : ''}
                  </p>
                </div>
                <div class="flex flex-wrap items-center gap-2 shrink-0">
                  ${op.estado === 'EMBARCADA_ACOSUX'
                    ? `<button type="button" class="btn-primary text-xs" onclick="UI.openAcosuxModal('${esc(op.id)}')">Enviar a Sistema Contable Acosux</button>`
                    : op.estado === 'ENVIADO_ACOSUX'
                      ? `<button type="button" class="btn-secondary text-xs" onclick="UI.openAcosuxModal('${esc(op.id)}')">Ver Resumen Acosux</button><button type="button" class="btn-secondary text-xs" onclick="UI.downloadAcosuxImport('${esc(op.id)}','xlsx')">Descargar .XLSX</button>`
                      : `<button type="button" class="btn-primary text-xs" onclick="UI.startDispatchForOP('${esc(op.id)}')">Despachar OP en Contenedor →</button>`
                  }
                </div>
              </div>
            `).join('')}
          </div>
        ` : ''}

        <div class="flex items-center gap-1 border-b border-[var(--border)] overflow-x-auto">
          <button type="button" class="subtab-btn ${tab === 'inventario' ? 'active' : ''}" onclick="UI.setSubTab('frio','inventario')">1. Inventario en Vivo Cámara de Frío (${coldStock.length})</button>
          <button type="button" class="subtab-btn ${tab === 'contenedores' ? 'active' : ''}" onclick="UI.setSubTab('frio','contenedores')">2. Despacho a Contenedor y Escaneo de Salida (${containers.length})</button>
        </div>

        ${tab === 'inventario' ? `
          <!-- Cold Room Chamber Cards -->
          <div class="grid grid-cols-1 md:grid-cols-3 gap-4">
            ${chambers.map(ch => `
              <button type="button" onclick="UI.setFrioFilterCamara('${this.frioFilterCamara === ch.name ? 'TODAS' : ch.name}')" class="surface-card p-4 text-left space-y-2 transition-colors cursor-pointer ${this.frioFilterCamara === ch.name ? 'border-[var(--primary)]' : ''}">
                <div class="flex items-center justify-between">
                  <span class="font-bold text-sm">${esc(ch.name)}</span>
                  <span class="badge badge-info">-19.5 °C</span>
                </div>
                <div class="text-xl font-bold tabular-nums">${fmtLbs(ch.lbs)} <span class="text-xs font-normal text-[var(--muted-foreground)]">lb</span></div>
                <div class="progress-track"><div class="progress-fill" style="width:${ch.pct}%;background-color:var(--primary);"></div></div>
                <div class="flex justify-between text-xs text-[var(--muted-foreground)]">
                  <span>${fmtInt(ch.cajetas)} cajetas (${ch.count} lotes)</span>
                  <span>Ocupación ${ch.pct}%</span>
                </div>
              </button>
            `).join('')}
          </div>

          <!-- 4-Filter Live Cold Room Stock Table -->
          <div class="surface-card p-4 space-y-4">
            <div class="flex flex-wrap items-center justify-between gap-2">
              <div>
                <h2 class="text-sm font-bold">Inventario Activo en Cámara de Frío (${filteredStock.length} de ${coldStock.length} lotes)</h2>
                <p class="text-xs text-[var(--muted-foreground)]">Filtre en tiempo real por Cámara/Estante, Orden de Producción, Talla y Lote de origen</p>
              </div>
              <div class="flex items-center gap-2">
                <button type="button" class="btn-secondary text-xs" onclick="UI.clearFrioFilters()">Limpiar Filtros</button>
                <button type="button" class="btn-primary text-xs" onclick="UI.setSubTab('frio','contenedores')">Ir a Despacho Contenedor</button>
              </div>
            </div>

            <div class="grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-5 gap-2.5">
              <div>
                <label class="field-label" for="flt-cam">Cámara</label>
                <select id="flt-cam" class="field-select text-xs" onchange="UI.setFrioFilterCamara(this.value)">
                  <option value="TODAS" ${this.frioFilterCamara === 'TODAS' ? 'selected' : ''}>Todas las Cámaras</option>
                  <option value="Cámara 1" ${this.frioFilterCamara === 'Cámara 1' ? 'selected' : ''}>Cámara 1</option>
                  <option value="Cámara 2" ${this.frioFilterCamara === 'Cámara 2' ? 'selected' : ''}>Cámara 2</option>
                  <option value="Cámara 3" ${this.frioFilterCamara === 'Cámara 3' ? 'selected' : ''}>Cámara 3</option>
                </select>
              </div>
              <div>
                <label class="field-label" for="flt-est">Estante / Rack</label>
                <input id="flt-est" class="field-input text-xs font-mono" placeholder="Ej. B3, A2..." value="${esc(this.frioFilterEstante)}" oninput="UI.frioFilterEstante = this.value; UI.render();" />
              </div>
              <div>
                <label class="field-label" for="flt-op">Orden de Producción</label>
                <select id="flt-op" class="field-select text-xs font-mono" onchange="UI.frioFilterOp = this.value; UI.render();">
                  <option value="TODAS">Todas las OPs</option>
                  ${state.ordenesProduccion.map(o => `<option value="${esc(o.id)}" ${this.frioFilterOp === o.id ? 'selected' : ''}>${esc(o.id)} (${esc(o.productoTalla)})</option>`).join('')}
                </select>
              </div>
              <div>
                <label class="field-label" for="flt-talla">Talla</label>
                <select id="flt-talla" class="field-select text-xs" onchange="UI.frioFilterTalla = this.value; UI.render();">
                  <option value="TODAS">Todas las Tallas</option>
                  ${TALLAS_CAMARON.map(t => `<option value="${t}" ${this.frioFilterTalla === t ? 'selected' : ''}>${t}</option>`).join('')}
                </select>
              </div>
              <div>
                <label class="field-label" for="flt-lot">Lote de Origen</label>
                <select id="flt-lot" class="field-select text-xs font-mono" onchange="UI.frioFilterLot = this.value; UI.render();">
                  <option value="TODOS">Todos los Lotes</option>
                  ${availableOriginLots.map(lid => `<option value="${esc(lid)}" ${this.frioFilterLot === lid ? 'selected' : ''}>${esc(lid)}</option>`).join('')}
                </select>
              </div>
            </div>

            <div class="overflow-x-auto">
              <table class="data-table">
                <thead>
                  <tr>
                    <th>Pasaporte QR</th>
                    <th>Ubicación Física</th>
                    <th>OP / Producto / Talla</th>
                    <th>Lotes de Origen</th>
                    <th>Cajetas / Peso</th>
                    <th>Tiempo Planta</th>
                    <th>Acción</th>
                  </tr>
                </thead>
                <tbody>
                  ${filteredStock.length === 0 ? `<tr><td colspan="7" class="text-center text-xs text-[var(--muted-foreground)] py-6">No existen lotes en Cámara de Frío que coincidan con los filtros activos.</td></tr>` : filteredStock.map(({ passport: c, lineage: lin, originLots }) => `
                    <tr>
                      <td>${this.qrChip(c.qrId)}</td>
                      <td class="text-xs">
                        <div class="font-semibold">${esc(c.detalleTecnico.camara)}</div>
                        <div class="font-mono text-[var(--muted-foreground)]">${esc(c.detalleTecnico.ubicacionRack)}</div>
                      </td>
                      <td class="text-xs">
                        <div class="font-mono font-bold">${esc(c.opId)}</div>
                        <div class="text-[var(--muted-foreground)]">${esc(c.detalleTecnico.presentacion)}</div>
                      </td>
                      <td class="font-mono text-xs">${originLots.map(l => `<span class="badge badge-neutral mr-1">${esc(l)}</span>`).join('')}</td>
                      <td class="tabular-nums text-xs">
                        <strong>${fmtLbs(c.pesos.disponibleLbs)} lb</strong>
                        <div class="text-[var(--muted-foreground)]">${fmtInt(c.detalleTecnico.cajetasCantidad)} cajas (${c.detalleTecnico.cajetaLbs} lb)</div>
                      </td>
                      <td class="font-mono text-xs tabular-nums text-[var(--muted-foreground)]">${esc(lin.totalPlantTimeLabel)}</td>
                      <td>
                        <button type="button" class="btn-secondary text-xs py-1 px-2" onclick="UI.openThermalModal('${esc(c.qrId)}')">${ICONS.printer}</button>
                      </td>
                    </tr>
                  `).join('')}
                </tbody>
              </table>
            </div>
          </div>
        ` : `
          <!-- Subtab 2: Despacho a Contenedor con Escaneo de Salida de Cámara y Cierre de OP -->
          <div class="grid grid-cols-1 xl:grid-cols-12 gap-5">
            <!-- Left Panel: Abrir Contenedor + Escáner de Salida de Cámara -->
            <div class="xl:col-span-5 space-y-4">
              <form class="surface-card p-4 space-y-3" onsubmit="UI.submitOpenContainerShell(event)">
                <div class="border-b border-[var(--border)] pb-2">
                  <h2 class="text-sm font-bold">1. Asignar Contenedor Reefer, Naviera y Sellos</h2>
                  <p class="text-xs text-[var(--muted-foreground)]">Abra un contenedor para una OP y luego escanee las cajas/masters que salen de Cámara de Frío</p>
                </div>
                <div class="grid grid-cols-2 gap-2.5">
                  <div>
                    <label class="field-label" for="dc-op">Orden de Producción *</label>
                    <select id="dc-op" class="field-select text-xs font-mono" required onchange="UI.dispatchTargetOpId = this.value">
                      ${state.ordenesProduccion.map(o => `<option value="${esc(o.id)}" ${this.dispatchTargetOpId === o.id ? 'selected' : ''}>${esc(o.id)} — ${esc(o.cliente.split(' ')[0])}</option>`).join('')}
                    </select>
                  </div>
                  <div>
                    <label class="field-label" for="dc-num">N.º Contenedor *</label>
                    <input id="dc-num" class="field-input text-xs font-mono uppercase" required value="HLXU-74209${state.counters.contenedor + 1}-8" />
                  </div>
                </div>
                <div class="grid grid-cols-2 gap-2.5">
                  <div>
                    <label class="field-label" for="dc-naviera">Naviera / Buque *</label>
                    <input id="dc-naviera" class="field-input text-xs" required value="Hapag-Lloyd · M/V Vigo Express" />
                  </div>
                  <div>
                    <label class="field-label" for="dc-puerto">Puerto Destino *</label>
                    <input id="dc-puerto" class="field-input text-xs" required value="${esc((state.ordenesProduccion.find(o => o.id === this.dispatchTargetOpId) || {}).destino || 'Vigo, España')}" />
                  </div>
                </div>
                <div class="grid grid-cols-3 gap-2.5">
                  <div>
                    <label class="field-label" for="dc-sello">Sello Naviero *</label>
                    <input id="dc-sello" class="field-input text-xs font-mono uppercase" required value="HL-EC-552104" />
                  </div>
                  <div>
                    <label class="field-label" for="dc-aduana">Sello Aduana</label>
                    <input id="dc-aduana" class="field-input text-xs font-mono uppercase" value="SENAE-26-8841" />
                  </div>
                  <div>
                    <label class="field-label" for="dc-temp">Setpoint °C</label>
                    <input id="dc-temp" type="number" step="0.5" class="field-input text-xs tabular-nums" value="-20.0" />
                  </div>
                </div>
                <button type="submit" class="btn-primary w-full text-xs">Abrir Contenedor Reefer para Estiba</button>
              </form>

              <!-- Live Exit Scanner into Active Open Container -->
              <div class="surface-card p-4 space-y-3">
                <div class="border-b border-[var(--border)] pb-2">
                  <h2 class="text-sm font-bold">2. Escanear Salida de Cámara → Contenedor</h2>
                  <p class="text-xs text-[var(--muted-foreground)]">Cada lectura da de baja el stock de Cámara de Frío y anexa el evento de embarque al QR</p>
                </div>

                ${!activeContainer ? `<div class="surface-subtle p-3 text-xs text-[var(--muted-foreground)]">Abra un Contenedor Reefer arriba para comenzar el escaneo de salida de cámara.</div>` : `
                  <div>
                    <label class="field-label" for="dc-active-cnt">Contenedor en Carga Activo</label>
                    <select id="dc-active-cnt" class="field-select text-xs font-mono" onchange="UI.dispatchActiveContainerQr = this.value; UI.render();">
                      ${openContainers.map(c => `<option value="${esc(c.qrId)}" ${c.qrId === activeContainer.qrId ? 'selected' : ''}>${esc(c.detalleTecnico.contenedorNum)} (${esc(c.opId)} · ${fmtLbs(c.pesos.netoInicialLbs)} lb)</option>`).join('')}
                    </select>
                  </div>

                  <form onsubmit="UI.submitDispatchScan(event, '${esc(activeContainer.qrId)}')" class="scan-reticle p-2.5 flex gap-2">
                    <input id="dc-scan-qr" class="field-input font-mono text-xs flex-1" placeholder="Escanear QR de Cajeta (ej. CAJ-26201-03)" autocomplete="off" />
                    <button type="submit" class="btn-primary text-xs shrink-0">Bajar Stock</button>
                  </form>

                  <div class="space-y-1.5 max-h-56 overflow-y-auto pr-1">
                    <div class="text-xs font-semibold text-[var(--muted-foreground)]">Stock en Cámara listo para escanear salida (${coldStock.length}):</div>
                    ${coldStock.length === 0 ? `<div class="text-xs text-[var(--muted-foreground)] py-2">Toda la mercadería disponible ya fue estibada.</div>` : coldStock.map(c => {
                      const sameOp = c.opId === activeContainer.opId;
                      return `
                        <div class="surface-subtle p-2 flex items-center justify-between gap-2 text-xs ${sameOp ? 'border-[var(--primary)]' : ''}">
                          <div class="min-w-0">
                            <div class="flex items-center gap-1.5">
                              <span class="font-mono font-bold">${esc(c.qrId)}</span>
                              <span class="badge ${sameOp ? 'badge-primary' : 'badge-neutral'}" style="font-size:11px;padding:0 5px;">${esc(c.opId)}</span>
                            </div>
                            <div class="text-[var(--muted-foreground)] truncate">${esc(c.detalleTecnico.camara)} ${esc(c.detalleTecnico.ubicacionRack)} · <strong>${fmtLbs(c.pesos.disponibleLbs)} lb</strong> (${fmtInt(c.detalleTecnico.cajetasCantidad)} cajas)</div>
                          </div>
                          <button type="button" class="btn-primary text-xs py-1 px-2 shrink-0" onclick="UI.scanCajetaIntoContainer('${esc(activeContainer.qrId)}','${esc(c.qrId)}')">Escanear →</button>
                        </div>
                      `;
                    }).join('')}
                  </div>
                `}
              </div>
            </div>

            <!-- Right Panel: Active & Dispatched Reefer Containers + Close & Mark OP Ready for Acosux -->
            <div class="surface-card p-4 xl:col-span-7 space-y-3">
              <div class="flex items-center justify-between gap-2">
                <div>
                  <h2 class="text-sm font-bold">Contenedores Reefer y Cierre de Embarque</h2>
                  <p class="text-xs text-[var(--muted-foreground)]">Al cerrar un contenedor se sella la cadena de cada cajeta y se marca la OP como "Embarcada - Lista para Acosux"</p>
                </div>
              </div>
              <div class="space-y-3">
                ${containers.map(cnt => {
                  const lin = Engine.resolveFullLineage(cnt.qrId);
                  const linkedOp = state.ordenesProduccion.find(o => o.id === cnt.opId);
                  return `
                    <div class="surface-subtle p-4 space-y-3 ${activeContainer && activeContainer.qrId === cnt.qrId ? 'border-[var(--primary)]' : ''}">
                      <div class="flex flex-wrap items-center justify-between gap-2">
                        <div class="flex items-center gap-2 flex-wrap">
                          ${this.qrChip(cnt.qrId)}
                          <span class="font-mono font-bold text-sm">${esc(cnt.detalleTecnico.contenedorNum)}</span>
                          ${this.statusBadge(cnt.estado)}
                          ${linkedOp && (linkedOp.estado === 'EMBARCADA_ACOSUX' || linkedOp.estado === 'ENVIADO_ACOSUX') ? this.statusBadge(linkedOp.estado) : ''}
                        </div>
                        <div class="text-sm font-bold tabular-nums">${fmtLbs(cnt.pesos.netoInicialLbs)} lb</div>
                      </div>
                      <div class="grid grid-cols-1 sm:grid-cols-3 gap-2 text-xs text-[var(--muted-foreground)]">
                        <div>OP / Naviera: <strong class="text-[var(--foreground)]">${esc(cnt.opId)} · ${esc(cnt.detalleTecnico.naviera)}</strong></div>
                        <div>Destino: <strong class="text-[var(--foreground)]">${esc(cnt.detalleTecnico.puertoDestino)}</strong></div>
                        <div>Sellos: <strong class="font-mono text-[var(--foreground)]">${esc(cnt.detalleTecnico.selloNaviero)}${cnt.detalleTecnico.selloAduana ? ' / ' + esc(cnt.detalleTecnico.selloAduana) : ''}</strong></div>
                      </div>
                      <div class="text-xs text-[var(--muted-foreground)] space-y-1">
                        <div>Cajetas estibadas (${(cnt.parentLinks || []).length}): ${(cnt.parentLinks || []).length ? cnt.parentLinks.map(l => `<button type="button" class="qr-chip mr-1 mb-1" onclick="UI.openPassportDrawer('${esc(l.qrId)}')">${esc(l.qrId)} (${fmtLbs(l.lbsConsumidas)} lb)</button>`).join('') : 'Ninguna escaneada aún'}</div>
                        <div>Herencia acumulada: <strong>${lin.originLotIds.join(', ') || 'Sin carga'}</strong> · <strong>${lin.timeline.length} hitos</strong> · Tiempo total planta: <strong>${esc(lin.totalPlantTimeLabel)}</strong></div>
                      </div>
                      <div class="flex flex-wrap items-center justify-end gap-2 pt-2 border-t border-[var(--border)]">
                        <button type="button" class="btn-secondary text-xs" onclick="UI.openThermalModal('${esc(cnt.qrId)}')">${ICONS.printer} Etiqueta</button>
                        <button type="button" class="btn-secondary text-xs" onclick="UI.openPassportDrawer('${esc(cnt.qrId)}')">Certificado Trazabilidad</button>
                        ${cnt.estado !== 'DESPACHADO'
                          ? `<button type="button" class="btn-primary text-xs" ${(cnt.parentLinks || []).length === 0 ? 'disabled' : ''} onclick="UI.dispatchContainer('${esc(cnt.qrId)}')">Cerrar Embarque y Marcar OP Lista para Acosux</button>`
                          : (linkedOp && linkedOp.estado === 'EMBARCADA_ACOSUX'
                              ? `<button type="button" class="btn-primary text-xs" onclick="UI.openAcosuxModal('${esc(linkedOp.id)}')">Enviar a Sistema Contable Acosux</button>`
                              : `<button type="button" class="btn-secondary text-xs" onclick="UI.openAcosuxModal('${esc(cnt.opId)}')">Ver Resumen Acosux</button>`)}
                      </div>
                    </div>
                  `;
                }).join('')}
              </div>
            </div>
          </div>
        `}
      `;
    },

    // =======================================================================
    // MODULE 6: INTEGRACIÓN ACOSUX Y AUDITORÍA (3 SUB-TABS)
    // =======================================================================
    viewAcosux() {
      const tab = this.subTabs.acosux || 'envio';
      const pending = state.acosuxQueue.filter(d => d.estado === 'PENDIENTE');
      const synced = state.acosuxQueue.filter(d => d.estado === 'SINCRONIZADO');
      const totalSyncedUsd = synced.reduce((s, d) => s + d.montoTotalUsd, 0);
      const totalPendingUsd = pending.reduce((s, d) => s + d.montoTotalUsd, 0);
      const previewDoc = state.acosuxQueue.find(d => d.id === this.acosuxPreviewId) || state.acosuxQueue[0] || null;

      const allOpRecons = state.ordenesProduccion.map(op => Engine.computeOPReconciliation(op.id)).filter(Boolean);
      const readyBillingOps = state.ordenesProduccion.filter(o => o.estado === 'EMBARCADA_ACOSUX');
      const sentBillingOps = state.ordenesProduccion.filter(o => o.estado === 'ENVIADO_ACOSUX');
      const selectedReconOpId = state.ordenesProduccion.some(o => o.id === this.acosuxReconcileOpId)
        ? this.acosuxReconcileOpId
        : (state.ordenesProduccion[0]?.id || null);
      const recon = selectedReconOpId ? Engine.computeOPReconciliation(selectedReconOpId) : null;
      const reconSummary = selectedReconOpId ? Engine.buildAcosuxBillingSummary(selectedReconOpId) : null;

      // QR Inspector data
      const allPassports = Object.values(state.passports);
      const auditSearch = (this.acosuxAuditSearch || '').trim().toUpperCase();
      const matchingPassports = auditSearch
        ? allPassports.filter(p =>
            p.qrId.toUpperCase().includes(auditSearch) ||
            (p.opId || '').toUpperCase().includes(auditSearch) ||
            (p.lotId || '').toUpperCase().includes(auditSearch) ||
            (p.origen?.granja || '').toUpperCase().includes(auditSearch) ||
            (p.detalleTecnico?.contenedorNum || '').toUpperCase().includes(auditSearch)
          )
        : allPassports;
      const selectedAuditQr = state.passports[this.acosuxAuditQr]
        ? this.acosuxAuditQr
        : (matchingPassports[0]?.qrId || allPassports[0]?.qrId || null);
      const auditLineage = selectedAuditQr ? Engine.resolveFullLineage(selectedAuditQr) : null;

      const chainCheck = Engine.verifyAuditChain();
      const filteredAudit = this.auditFilter === 'TODOS' ? [...state.auditLog].reverse() : [...state.auditLog].filter(a => a.nivel === this.auditFilter).reverse();

      const renderGenealogyTree = (lin) => {
        if (!lin) return '';
        const p = lin.passport;
        const uniqueOrigins = [];
        const seenO = new Set();
        lin.origins.forEach(o => {
          const key = `${o.lotId}|${o.piscina}|${o.guiaFicha}`;
          if (!seenO.has(key)) { seenO.add(key); uniqueOrigins.push(o); }
        });
        const ancBins = lin.ancestors.map(a => a.passport).filter(x => x.tipo === 'BIN');
        const ancProc = lin.ancestors.map(a => a.passport).filter(x => x.tipo === 'LOTE_PROCESO' || x.tipo === 'REPROCESO');
        const ancCaj = lin.ancestors.map(a => a.passport).filter(x => x.tipo === 'CAJETA');
        const descList = lin.descendants || [];

        const columns = [
          {
            title: `1. Piscinas / Guías (${uniqueOrigins.length})`,
            items: uniqueOrigins.map(o => `
              <div class="surface-subtle p-2 text-xs space-y-0.5">
                <div class="font-mono font-bold text-[var(--primary)]">${esc(o.lotId)} · ${esc(o.piscina)}</div>
                <div class="font-medium truncate">${esc(o.granja)}</div>
                <div class="text-[var(--muted-foreground)] font-mono">Guía ${esc(o.guiaFicha)} · ${esc(o.certificacion)}</div>
              </div>
            `)
          },
          {
            title: `2. Bines QR (${ancBins.length + (p.tipo === 'BIN' ? 1 : 0)})`,
            items: [...ancBins, ...(p.tipo === 'BIN' ? [p] : [])].map(b => `
              <button type="button" onclick="UI.selectAuditQr('${esc(b.qrId)}')" class="w-full text-left p-2 rounded-lg border text-xs transition-colors cursor-pointer ${b.qrId === p.qrId ? 'border-[var(--primary)] bg-[color-mix(in_srgb,var(--primary)_10%,transparent)]' : 'border-[var(--border)] bg-[var(--card)] hover:border-[var(--primary)]'}">
                <div class="font-mono font-bold truncate">${esc(b.qrId)}</div>
                <div class="text-[var(--muted-foreground)] tabular-nums">${fmtLbs(b.pesos.netoInicialLbs)} lb · Disp. ${fmtLbs(b.pesos.disponibleLbs)} lb</div>
              </button>
            `)
          },
          {
            title: `3. Proceso / Reproceso (${ancProc.length + ((p.tipo === 'LOTE_PROCESO' || p.tipo === 'REPROCESO') ? 1 : 0)})`,
            items: [...ancProc, ...((p.tipo === 'LOTE_PROCESO' || p.tipo === 'REPROCESO') ? [p] : [])].map(pr => `
              <button type="button" onclick="UI.selectAuditQr('${esc(pr.qrId)}')" class="w-full text-left p-2 rounded-lg border text-xs transition-colors cursor-pointer ${pr.qrId === p.qrId ? 'border-[var(--primary)] bg-[color-mix(in_srgb,var(--primary)_10%,transparent)]' : 'border-[var(--border)] bg-[var(--card)] hover:border-[var(--primary)]'}">
                <div class="font-mono font-bold truncate">${esc(pr.qrId)}</div>
                <div class="text-[var(--muted-foreground)] tabular-nums">${esc(pr.tipo)} · ${fmtLbs(pr.pesos.netoInicialLbs)} lb (Merma ${fmtLbs(pr.pesos.mermaLbs)} lb)</div>
              </button>
            `)
          },
          {
            title: `4. Cajetas / Masters (${ancCaj.length + (p.tipo === 'CAJETA' ? 1 : 0)})`,
            items: [...ancCaj, ...(p.tipo === 'CAJETA' ? [p] : [])].map(cj => `
              <button type="button" onclick="UI.selectAuditQr('${esc(cj.qrId)}')" class="w-full text-left p-2 rounded-lg border text-xs transition-colors cursor-pointer ${cj.qrId === p.qrId ? 'border-[var(--primary)] bg-[color-mix(in_srgb,var(--primary)_10%,transparent)]' : 'border-[var(--border)] bg-[var(--card)] hover:border-[var(--primary)]'}">
                <div class="font-mono font-bold truncate">${esc(cj.qrId)}</div>
                <div class="text-[var(--muted-foreground)] tabular-nums">${fmtInt(cj.detalleTecnico?.cajetasCantidad || 0)} cajas · ${fmtLbs(cj.pesos.netoInicialLbs)} lb</div>
              </button>
            `)
          },
          {
            title: `5. Descendientes / Contenedor (${descList.length + (p.tipo === 'CONTENEDOR' ? 1 : 0)})`,
            items: [
              ...(p.tipo === 'CONTENEDOR' ? [`
                <div class="p-2 rounded-lg border border-[var(--primary)] bg-[color-mix(in_srgb,var(--primary)_10%,transparent)] text-xs">
                  <div class="font-mono font-bold">${esc(p.qrId)}</div>
                  <div class="font-mono text-[var(--muted-foreground)]">${esc(p.detalleTecnico?.contenedorNum || '')} · ${fmtLbs(p.pesos.netoInicialLbs)} lb</div>
                </div>
              `] : []),
              ...descList.map(d => `
                <button type="button" onclick="UI.selectAuditQr('${esc(d.qrId)}')" class="w-full text-left p-2 rounded-lg border border-[var(--border)] bg-[var(--card)] hover:border-[var(--primary)] text-xs cursor-pointer">
                  <div class="font-mono font-bold truncate">${esc(d.qrId)}</div>
                  <div class="text-[var(--muted-foreground)] tabular-nums">${esc(d.tipo)} · ${fmtLbs(d.lbsConsumidas)} lb heredadas</div>
                </button>
              `)
            ]
          }
        ];

        return `
          <div class="grid grid-cols-1 md:grid-cols-3 xl:grid-cols-5 gap-3">
            ${columns.map(col => `
              <div class="surface-subtle p-2.5 space-y-2">
                <div class="text-xs font-bold text-[var(--muted-foreground)] border-b border-[var(--border)] pb-1.5">${esc(col.title)}</div>
                <div class="space-y-1.5 max-h-56 overflow-y-auto pr-0.5">
                  ${col.items.length ? col.items.join('') : '<div class="text-xs text-[var(--muted-foreground)] py-2">Sin nodos en esta etapa</div>'}
                </div>
              </div>
            `).join('')}
          </div>
        `;
      };

      return `
        <div class="flex items-center gap-1 border-b border-[var(--border)] overflow-x-auto">
          <button type="button" class="subtab-btn ${tab === 'envio' ? 'active' : ''}" onclick="UI.setSubTab('acosux','envio')">1. Envío a Acosux / Facturación (${readyBillingOps.length} OPs listas)</button>
          <button type="button" class="subtab-btn ${tab === 'conciliacion' ? 'active' : ''}" onclick="UI.setSubTab('acosux','conciliacion')">2. Conciliación y Cuadre por OP (${allOpRecons.length})</button>
          <button type="button" class="subtab-btn ${tab === 'auditoria' ? 'active' : ''}" onclick="UI.setSubTab('acosux','auditoria')">3. Inspector QR y Bitácora Inmutable (${allPassports.length} QRs)</button>
        </div>

        ${tab === 'envio' ? `
          <!-- KPI Summary Row -->
          <div class="grid grid-cols-1 sm:grid-cols-2 xl:grid-cols-4 gap-4">
            <div class="surface-card p-4">
              <div class="text-xs font-semibold text-[var(--muted-foreground)] uppercase">OPs Embarcadas para Acosux</div>
              <div class="text-2xl font-bold tabular-nums mt-1" style="color:${readyBillingOps.length ? 'var(--warning)' : 'var(--success)'};">${readyBillingOps.length}</div>
              <div class="text-xs text-[var(--muted-foreground)] mt-1">${sentBillingOps.length} OP(s) ya enviadas a facturación</div>
            </div>
            <div class="surface-card p-4">
              <div class="text-xs font-semibold text-[var(--muted-foreground)] uppercase">Contabilizado en Acosux</div>
              <div class="text-2xl font-bold tabular-nums mt-1" style="color:var(--success);">${fmtUsd(totalSyncedUsd)}</div>
              <div class="text-xs text-[var(--muted-foreground)] mt-1">${synced.length} comprobantes confirmados</div>
            </div>
            <div class="surface-card p-4">
              <div class="text-xs font-semibold text-[var(--muted-foreground)] uppercase">Asientos Pendientes</div>
              <div class="text-2xl font-bold tabular-nums mt-1" style="color:var(--warning);">${fmtUsd(totalPendingUsd)}</div>
              <div class="text-xs text-[var(--muted-foreground)] mt-1">${pending.length} asientos con control idempotente</div>
            </div>
            <div class="surface-card p-4 flex flex-col justify-between gap-2">
              <div class="text-xs font-semibold text-[var(--muted-foreground)] uppercase">Conector Acosux ERP · ${esc(state.meta.codEmpresaAcosux)}</div>
              <div class="flex flex-wrap gap-2">
                <button type="button" class="btn-primary text-xs flex-1" onclick="UI.syncAllAcosux()" ${pending.length === 0 ? 'disabled' : ''}>Transmitir Asientos (${pending.length})</button>
                <button type="button" class="btn-secondary text-xs" onclick="UI.exportAcosuxJSON()">JSON</button>
              </div>
            </div>
          </div>

          <!-- Primary Production Orders Billing Panel (EMBARCADA_ACOSUX -> Enviar a Sistema Contable Acosux) -->
          <div class="surface-card p-4 space-y-3">
            <div class="flex flex-wrap items-center justify-between gap-2">
              <div>
                <h2 class="text-sm font-bold">Órdenes de Producción — Facturación y Envío al Sistema Contable Acosux</h2>
                <p class="text-xs text-[var(--muted-foreground)]">Verifique el cuadre integral, cadena de lotes/piscinas y confirme el envío para facturación contable o descargue el archivo de importación (.CSV / .XLSX)</p>
              </div>
              <button type="button" class="btn-secondary text-xs" onclick="UI.setSubTab('acosux','conciliacion')">Ver Cuadre de Masa por OP →</button>
            </div>
            <div class="space-y-3">
              ${state.ordenesProduccion.map(op => {
                const sum = Engine.buildAcosuxBillingSummary(op.id);
                const r = sum.reconciliation;
                const cntText = sum.containers.map(c => c.contenedorNum).join(', ') || op.contenedorDespacho || 'En proceso en planta';
                return `
                  <div class="surface-subtle p-4 space-y-3" style="${op.estado === 'EMBARCADA_ACOSUX' ? 'border-left: 4px solid var(--warning);' : op.estado === 'ENVIADO_ACOSUX' ? 'border-left: 4px solid var(--success);' : ''}">
                    <div class="flex flex-wrap items-center justify-between gap-2">
                      <div class="flex flex-wrap items-center gap-2">
                        <span class="font-mono font-bold text-sm px-2 py-0.5 rounded bg-[var(--card)] border border-[var(--border)]">${esc(op.id)}</span>
                        <span class="font-semibold text-sm">${esc(op.cliente)}</span>
                        <span class="text-xs text-[var(--muted-foreground)]">· ${esc(op.destino)}</span>
                        ${this.statusBadge(op.estado)}
                        <span class="badge ${r.cuadreExacto ? 'badge-success' : 'badge-error'}">Cuadre Δ ${fmtLbs(r.deltaTotalLbs)} lb</span>
                      </div>
                      <div class="text-right tabular-nums">
                        <div class="text-sm font-bold">${fmtUsd(sum.totalFobUsd)} <span class="text-xs font-normal text-[var(--muted-foreground)]">FOB est.</span></div>
                        <div class="text-xs text-[var(--muted-foreground)]">${fmtInt(sum.totalCajas)} cajas · ${fmtLbs(sum.totalLibrasNetas)} lb netas</div>
                      </div>
                    </div>

                    <div class="grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-4 gap-2 text-xs text-[var(--muted-foreground)]">
                      <div>Producto / Talla: <strong class="text-[var(--foreground)]">${esc(op.productoTalla)}</strong> (Caja ${op.presentacionCajetaLbs} lb)</div>
                      <div>Contenedor / Sellos: <strong class="font-mono text-[var(--foreground)]">${esc(cntText)}</strong></div>
                      <div>Rendimiento Final: <strong class="tabular-nums" style="color:var(--success);">${fmtPct(r.rendimientoFinalPct)}</strong> (Merma ${fmtLbs(r.mermasTotalesLbs)} lb)</div>
                      <div>Lotes Respaldados: <strong class="font-mono text-[var(--foreground)]">${esc(sum.originChain.map(o => o.lotId).join(', ') || '—')}</strong></div>
                    </div>

                    ${op.estado === 'ENVIADO_ACOSUX' ? `
                      <div class="p-2.5 rounded-lg text-xs flex flex-wrap items-center justify-between gap-2" style="background-color:color-mix(in srgb, var(--success) 10%, var(--card)); border:1px solid color-mix(in srgb, var(--success) 30%, transparent);">
                        <div>
                          <strong style="color:var(--success);">Transmitido a Acosux ERP</strong> · Comprobante <strong class="font-mono">${esc(op.acosuxComprobante)}</strong> · Fecha <span class="font-mono">${fmtDateTime(op.acosuxEnviadoEn)}</span>
                        </div>
                        <div class="font-mono text-[var(--muted-foreground)]">Sello Auditoría: <strong class="text-[var(--foreground)]">${esc(op.acosuxSelloAuditoria)}</strong></div>
                      </div>
                    ` : ''}

                    <div class="flex flex-wrap items-center justify-between gap-2 pt-2 border-t border-[var(--border)]">
                      <div class="flex flex-wrap items-center gap-1.5">
                        <button type="button" class="btn-secondary text-xs py-1 px-2.5" onclick="UI.openReconcileOP('${esc(op.id)}')">Auditar Cuadre OP</button>
                        <button type="button" class="btn-secondary text-xs py-1 px-2.5" onclick="UI.downloadAcosuxImport('${esc(op.id)}','csv')">Descargar .CSV</button>
                        <button type="button" class="btn-secondary text-xs py-1 px-2.5" onclick="UI.downloadAcosuxImport('${esc(op.id)}','xlsx')">Descargar .XLSX</button>
                      </div>
                      <div class="flex items-center gap-2">
                        ${op.estado === 'EMBARCADA_ACOSUX'
                          ? `<button type="button" class="btn-primary text-xs" onclick="UI.openAcosuxModal('${esc(op.id)}')">Enviar a Sistema Contable Acosux</button>`
                          : op.estado === 'ENVIADO_ACOSUX'
                            ? `<button type="button" class="btn-secondary text-xs" onclick="UI.openAcosuxModal('${esc(op.id)}')">Ver Consolidado Enviado</button>`
                            : `<button type="button" class="btn-secondary text-xs" onclick="UI.navigate('frio','contenedores')">Completar Embarque en Frío →</button>`
                        }
                      </div>
                    </div>
                  </div>
                `;
              }).join('')}
            </div>
          </div>

          <!-- Accounting Voucher Queue & JSON Payload -->
          <div class="grid grid-cols-1 xl:grid-cols-12 gap-5">
            <div class="surface-card p-4 xl:col-span-8">
              <h2 class="text-sm font-bold mb-3">Asientos de Inventario, Producción y Facturación para Acosux</h2>
              <div class="overflow-x-auto">
                <table class="data-table">
                  <thead>
                    <tr><th>Documento</th><th>Tipo / OP</th><th>Cuentas (Debe / Haber)</th><th>Libras / Monto</th><th>Estado / ACK</th><th>Acción</th></tr>
                  </thead>
                  <tbody>
                    ${state.acosuxQueue.map(doc => `
                      <tr class="${previewDoc && previewDoc.id === doc.id ? 'bg-[color-mix(in_srgb,var(--primary)_6%,transparent)]' : ''}">
                        <td class="font-mono text-xs">
                          <button type="button" class="font-bold hover:underline" style="color:var(--primary);" onclick="UI.selectAcosuxPreview('${esc(doc.id)}')">${esc(doc.id)}</button>
                          <div class="text-[var(--muted-foreground)]">${esc(doc.documentoRef)}</div>
                        </td>
                        <td class="text-xs"><span class="badge badge-neutral">${esc(doc.tipo)}</span><div class="font-mono text-[var(--muted-foreground)] mt-0.5">${esc(doc.opId)}</div></td>
                        <td class="text-xs"><div>D: ${esc(doc.cuentaDebe)}</div><div>H: ${esc(doc.cuentaHaber)}</div></td>
                        <td class="tabular-nums text-xs"><strong>${fmtUsd(doc.montoTotalUsd)}</strong><div class="text-[var(--muted-foreground)]">${fmtLbs(doc.libras)} lb</div></td>
                        <td class="text-xs">${this.statusBadge(doc.estado)}${doc.comprobanteAcosux ? `<div class="font-mono text-[var(--muted-foreground)] mt-0.5">${esc(doc.comprobanteAcosux)}</div>` : ''}</td>
                        <td>${doc.estado === 'PENDIENTE' ? `<button type="button" class="btn-primary text-xs py-1 px-2.5" onclick="UI.syncOneAcosux('${esc(doc.id)}')">Enviar</button>` : `<button type="button" class="btn-secondary text-xs py-1 px-2.5" onclick="UI.selectAcosuxPreview('${esc(doc.id)}')">Payload</button>`}</td>
                      </tr>
                    `).join('')}
                  </tbody>
                </table>
              </div>
            </div>
            <div class="surface-card p-4 xl:col-span-4 space-y-3">
              <div class="flex items-center justify-between gap-2"><h2 class="text-sm font-bold">Payload Contable Acosux</h2>${previewDoc ? this.statusBadge(previewDoc.estado) : ''}</div>
              ${previewDoc ? `<pre class="surface-subtle p-3 text-xs font-mono overflow-x-auto leading-relaxed" style="max-height:420px;">${esc(JSON.stringify({
                codEmpresa: state.meta.codEmpresaAcosux, rucEmisor: state.meta.ruc, idempotencyKey: previewDoc.id,
                tipoComprobante: previewDoc.tipo, fechaContable: previewDoc.fecha.slice(0, 10), ordenProduccion: previewDoc.opId,
                centroCosto: previewDoc.centroCosto, referenciaPlanta: previewDoc.documentoRef, pasaportesQR: previewDoc.qrIds,
                cantidadLibras: previewDoc.libras, montoUSD: previewDoc.montoTotalUsd,
                asiento: [{ cuenta: previewDoc.cuentaDebe, debe: previewDoc.montoTotalUsd, haber: 0 }, { cuenta: previewDoc.cuentaHaber, debe: 0, haber: previewDoc.montoTotalUsd }],
                comprobanteAcosux: previewDoc.comprobanteAcosux, hashIntegridad: previewDoc.hashIntegridad
              }, null, 2))}</pre>` : ''}
            </div>
          </div>

        ` : tab === 'conciliacion' ? `
          <!-- Subtab 2: Panel de Cuadre por Orden de Producción -->
          <div class="surface-card p-4 space-y-4">
            <div class="flex flex-wrap items-center justify-between gap-3">
              <div>
                <h2 class="text-sm font-bold">Conciliación Integral de Masa por Orden de Producción</h2>
                <p class="text-xs text-[var(--muted-foreground)]">Verificación automática de punta a punta: Remitidas de Piscina vs. Recibidas vs. Bines vs. Procesadas vs. Empacadas vs. Mermas y Despachadas</p>
              </div>
              <div class="flex items-center gap-2">
                <label class="text-xs font-semibold text-[var(--muted-foreground)]" for="recon-op-sel">OP a Auditar:</label>
                <select id="recon-op-sel" class="field-select text-xs font-mono w-auto" onchange="UI.acosuxReconcileOpId = this.value; UI.render();">
                  ${state.ordenesProduccion.map(o => `<option value="${esc(o.id)}" ${o.id === selectedReconOpId ? 'selected' : ''}>${esc(o.id)} — ${esc(o.productoTalla)}</option>`).join('')}
                </select>
              </div>
            </div>

            <!-- Global Comparison Table -->
            <div class="overflow-x-auto">
              <table class="data-table">
                <thead>
                  <tr>
                    <th>Orden OP</th>
                    <th>Remitidas</th>
                    <th>Recibidas</th>
                    <th>Bines Disp.</th>
                    <th>En Proceso / Rep.</th>
                    <th>Empacadas</th>
                    <th>Despachadas</th>
                    <th>Mermas</th>
                    <th>Rendimiento</th>
                    <th>Cuadre (Δ)</th>
                  </tr>
                </thead>
                <tbody>
                  ${allOpRecons.map(r => `
                    <tr class="${r.op.id === selectedReconOpId ? 'bg-[color-mix(in_srgb,var(--primary)_7%,transparent)]' : ''}">
                      <td>
                        <button type="button" class="font-mono text-xs font-bold hover:underline" style="color:var(--primary);" onclick="UI.acosuxReconcileOpId='${esc(r.op.id)}'; UI.render();">${esc(r.op.id)}</button>
                        <div class="text-xs text-[var(--muted-foreground)]">${esc(r.op.cliente)}</div>
                      </td>
                      <td class="tabular-nums text-xs">${fmtLbs(r.remitidasLbs)} lb</td>
                      <td class="tabular-nums text-xs font-semibold">${fmtLbs(r.recibidasLbs)} lb</td>
                      <td class="tabular-nums text-xs">${fmtLbs(r.binesDisponiblesLbs)} lb</td>
                      <td class="tabular-nums text-xs">${fmtLbs(r.wipDisponibleLbs)} lb</td>
                      <td class="tabular-nums text-xs font-semibold">${fmtLbs(r.empacadasLbs)} lb</td>
                      <td class="tabular-nums text-xs" style="color:var(--success);">${fmtLbs(r.despachadasContenedorLbs)} lb</td>
                      <td class="tabular-nums text-xs" style="color:var(--warning);">${fmtLbs(r.mermasTotalesLbs)} lb</td>
                      <td class="tabular-nums text-xs font-bold">${fmtPct(r.rendimientoFinalPct)}</td>
                      <td><span class="badge ${r.cuadreExacto ? 'badge-success' : 'badge-error'} font-mono">${r.cuadreExacto ? 'Exacto · Δ 0.0 lb' : 'Δ ' + fmtLbs(r.deltaTotalLbs) + ' lb'}</span></td>
                    </tr>
                  `).join('')}
                </tbody>
              </table>
            </div>
          </div>

          ${recon ? `
            <div class="surface-card p-4 space-y-4">
              <div class="flex flex-wrap items-center justify-between gap-3 pb-3 border-b border-[var(--border)]">
                <div class="space-y-1">
                  <div class="flex flex-wrap items-center gap-2">
                    <span class="font-mono font-bold text-base">${esc(recon.op.id)}</span>
                    <span class="font-semibold text-sm">${esc(recon.op.cliente)}</span>
                    ${this.statusBadge(recon.op.estado)}
                    <span class="badge ${recon.cuadreExacto ? 'badge-success' : 'badge-error'}">${recon.cuadreExacto ? 'Cuadre Exacto Verificado (Δ = 0.00 lb)' : `Descuadre Δ ${fmtLbs(recon.deltaTotalLbs)} lb`}</span>
                  </div>
                  <p class="text-xs text-[var(--muted-foreground)]">${esc(recon.op.productoTalla)} · Meta ${fmtLbs(recon.op.librasMeta)} lb (${fmtInt(recon.op.cajetasMeta)} cajas de ${recon.op.presentacionCajetaLbs} lb) · ${recon.lotesCount} lotes aprobados</p>
                </div>
                <div class="flex flex-wrap items-center gap-2">
                  <button type="button" class="btn-secondary text-xs" onclick="UI.downloadAcosuxImport('${esc(recon.op.id)}','csv')">Exportar Cuadre .CSV</button>
                  <button type="button" class="btn-secondary text-xs" onclick="UI.downloadAcosuxImport('${esc(recon.op.id)}','xlsx')">Exportar Libro .XLSX</button>
                  ${recon.op.estado === 'EMBARCADA_ACOSUX' ? `<button type="button" class="btn-primary text-xs" onclick="UI.openAcosuxModal('${esc(recon.op.id)}')">Enviar a Sistema Contable Acosux</button>` : ''}
                </div>
              </div>

              <!-- 6-Step Balance Cards -->
              <div class="grid grid-cols-2 sm:grid-cols-3 lg:grid-cols-6 gap-3">
                <div class="surface-subtle p-3">
                  <div class="text-xs text-[var(--muted-foreground)]">1. Remitidas Piscina</div>
                  <div class="text-lg font-bold tabular-nums mt-0.5">${fmtLbs(recon.remitidasLbs)} <span class="text-xs font-normal">lb</span></div>
                  <div class="text-xs text-[var(--muted-foreground)] mt-0.5">Dif. transp.: ${fmtLbs(recon.difTransporteLbs)} lb</div>
                </div>
                <div class="surface-subtle p-3">
                  <div class="text-xs text-[var(--muted-foreground)]">2. Recibidas Planta</div>
                  <div class="text-lg font-bold tabular-nums mt-0.5">${fmtLbs(recon.recibidasLbs)} <span class="text-xs font-normal">lb</span></div>
                  <div class="text-xs text-[var(--muted-foreground)] mt-0.5">Bines disp.: ${fmtLbs(recon.binesDisponiblesLbs)} lb</div>
                </div>
                <div class="surface-subtle p-3">
                  <div class="text-xs text-[var(--muted-foreground)]">3. Procesadas (Consumo)</div>
                  <div class="text-lg font-bold tabular-nums mt-0.5">${fmtLbs(recon.procesadasLbs)} <span class="text-xs font-normal">lb</span></div>
                  <div class="text-xs text-[var(--muted-foreground)] mt-0.5">En piso WIP: ${fmtLbs(recon.wipDisponibleLbs)} lb</div>
                </div>
                <div class="surface-subtle p-3">
                  <div class="text-xs text-[var(--muted-foreground)]">4. Empacadas Totales</div>
                  <div class="text-lg font-bold tabular-nums mt-0.5" style="color:var(--primary);">${fmtLbs(recon.empacadasLbs)} <span class="text-xs font-normal">lb</span></div>
                  <div class="text-xs text-[var(--muted-foreground)] mt-0.5">${fmtInt(recon.totalCajas)} cajetas</div>
                </div>
                <div class="surface-subtle p-3">
                  <div class="text-xs text-[var(--muted-foreground)]">5. Mermas Acumuladas</div>
                  <div class="text-lg font-bold tabular-nums mt-0.5" style="color:var(--warning);">${fmtLbs(recon.mermasTotalesLbs)} <span class="text-xs font-normal">lb</span></div>
                  <div class="text-xs text-[var(--muted-foreground)] mt-0.5">Rendimiento ${fmtPct(recon.rendimientoFinalPct)}</div>
                </div>
                <div class="surface-subtle p-3">
                  <div class="text-xs text-[var(--muted-foreground)]">6. Despachadas Reefer</div>
                  <div class="text-lg font-bold tabular-nums mt-0.5" style="color:var(--success);">${fmtLbs(recon.despachadasContenedorLbs)} <span class="text-xs font-normal">lb</span></div>
                  <div class="text-xs text-[var(--muted-foreground)] mt-0.5">Frío: ${fmtLbs(recon.camaraFrioLbs)} · Cong: ${fmtLbs(recon.congelandoLbs)}</div>
                </div>
              </div>

              <!-- Mathematical Mass-Balance Equation Verification -->
              <div class="p-3.5 rounded-lg text-xs space-y-1.5" style="background-color:color-mix(in srgb, ${recon.cuadreExacto ? 'var(--success)' : 'var(--error)'} 9%, var(--card)); border:1px solid color-mix(in srgb, ${recon.cuadreExacto ? 'var(--success)' : 'var(--error)'} 30%, transparent);">
                <div class="font-bold">Ecuación de Balance de Masa Auditada (${esc(recon.op.id)}):</div>
                <div class="font-mono tabular-nums">
                  Recibidas (${fmtLbs(recon.recibidasLbs)} lb) = Lab (${fmtLbs(recon.pendienteLabLbs)}) + Bines Disp. (${fmtLbs(recon.binesDisponiblesLbs)}) + WIP/Reproceso (${fmtLbs(recon.wipDisponibleLbs)}) + Congelación (${fmtLbs(recon.congelandoLbs)}) + Cámara Frío (${fmtLbs(recon.camaraFrioLbs)}) + Contenedor (${fmtLbs(recon.despachadasContenedorLbs)}) + Mermas (${fmtLbs(recon.mermasTotalesLbs)}) = <strong>${fmtLbs(recon.saldoContabilizadoPlantaLbs)} lb</strong> · <strong>Δ = ${fmtLbs(recon.deltaTotalLbs)} lb</strong>
                </div>
              </div>

              <!-- Origin Lots Backing Table -->
              <div class="space-y-2">
                <h3 class="text-xs font-bold uppercase tracking-wide text-[var(--muted-foreground)]">Lotes de Pesca, Piscinas y Guías Aportantes (${reconSummary ? reconSummary.originChain.length : 0})</h3>
                <div class="overflow-x-auto">
                  <table class="data-table">
                    <thead>
                      <tr><th>Lote</th><th>Granja / Piscina / Sector</th><th>N.º Guía</th><th>Certificación</th><th>Remitidas vs Recibidas</th><th>Bines / Cajetas QR</th></tr>
                    </thead>
                    <tbody>
                      ${(reconSummary?.originChain || []).map(o => `
                        <tr>
                          <td class="font-mono text-xs font-bold">${esc(o.lotId)}</td>
                          <td class="text-xs"><div class="font-semibold">${esc(o.granja)}</div><div class="text-[var(--muted-foreground)]">Piscina ${esc(o.piscina)} · ${esc(o.sector)} (${esc(o.codigoINP)})</div></td>
                          <td class="font-mono text-xs">${esc(o.guiaFicha)}</td>
                          <td class="text-xs"><span class="badge ${o.certValid ? 'badge-success' : 'badge-error'}">${esc(o.certificacion)}</span><div class="text-[var(--muted-foreground)] font-mono mt-0.5">Vig. ${esc(o.certVigencia)}</div></td>
                          <td class="tabular-nums text-xs"><div>Rem: ${fmtLbs(o.librasRemitidas)} lb</div><div><strong>Rec: ${fmtLbs(o.librasRecibidas)} lb</strong></div></td>
                          <td class="text-xs">
                            <div class="flex flex-wrap gap-1">
                              ${o.binIds.slice(0, 2).map(id => `<button type="button" class="qr-chip" onclick="UI.inspectQrInAuditor('${esc(id)}')">${esc(id)}</button>`).join('')}
                              ${o.binIds.length > 2 ? `<span class="badge badge-neutral">+${o.binIds.length - 2} bines</span>` : ''}
                              ${o.cajetaIds.map(id => `<button type="button" class="qr-chip" onclick="UI.inspectQrInAuditor('${esc(id)}')">${esc(id)}</button>`).join('')}
                            </div>
                          </td>
                        </tr>
                      `).join('')}
                    </tbody>
                  </table>
                </div>
              </div>
            </div>
          ` : ''}

        ` : `
          <!-- Subtab 3: Buscador / Inspector de QR + Árbol Genealógico + Bitácora Inmutable -->
          <div class="surface-card p-4 space-y-4">
            <div class="flex flex-wrap items-center justify-between gap-3 border-b border-[var(--border)] pb-3">
              <div>
                <h2 class="text-sm font-bold">Buscador / Inspector de Pasaportes QR (Árbol Genealógico Completo)</h2>
                <p class="text-xs text-[var(--muted-foreground)]">Ingrese o seleccione cualquier código QR (Bin, Proceso, Reproceso, Cajeta o Contenedor) para auditar su genealogía y cada evento acumulado</p>
              </div>
              ${auditLineage ? `
                <div class="flex flex-wrap items-center gap-2">
                  <button type="button" class="btn-secondary text-xs" onclick="UI.openThermalModal('${esc(auditLineage.passport.qrId)}')">${ICONS.printer} Etiqueta Térmica</button>
                  <button type="button" class="btn-primary text-xs" onclick="UI.openPassportDrawer('${esc(auditLineage.passport.qrId)}')">Abrir Pasaporte Completo</button>
                </div>
              ` : ''}
            </div>

            <div class="grid grid-cols-1 md:grid-cols-12 gap-3 items-end">
              <div class="md:col-span-5">
                <label class="field-label" for="audit-qr-search">Buscar QR por Código, Lote, OP, Granja o Contenedor</label>
                <input id="audit-qr-search" class="field-input font-mono text-xs" placeholder="Ej. CAJ-26201-03, BIN-EXP26501-01, QR-CNT-2026-0001..." value="${esc(this.acosuxAuditSearch)}" oninput="UI.acosuxAuditSearch = this.value; UI.render();" />
              </div>
              <div class="md:col-span-5">
                <label class="field-label" for="audit-qr-select">Seleccionar Pasaporte QR (${matchingPassports.length} resultados)</label>
                <select id="audit-qr-select" class="field-select font-mono text-xs" onchange="UI.selectAuditQr(this.value)">
                  ${matchingPassports.map(p => `<option value="${esc(p.qrId)}" ${p.qrId === selectedAuditQr ? 'selected' : ''}>[${esc(p.tipo)}] ${esc(p.qrId)} — ${esc(p.opId)} (${esc(STAGE_LABELS[p.etapaActual] || p.etapaActual)})</option>`).join('')}
                </select>
              </div>
              <div class="md:col-span-2">
                <button type="button" class="btn-secondary text-xs w-full" onclick="UI.acosuxAuditSearch=''; UI.render();">Limpiar</button>
              </div>
            </div>

            ${auditLineage ? `
              <!-- Selected QR Header Summary -->
              <div class="surface-subtle p-3.5 flex flex-wrap items-center justify-between gap-3">
                <div class="space-y-1">
                  <div class="flex flex-wrap items-center gap-2">
                    <span class="font-mono font-bold text-sm text-[var(--primary)]">${esc(auditLineage.passport.qrId)}</span>
                    <span class="badge badge-neutral">${esc(auditLineage.passport.tipo)}</span>
                    ${this.statusBadge(auditLineage.passport.estado)}
                    <span class="font-mono text-xs text-[var(--muted-foreground)]">${esc(auditLineage.passport.opId)}</span>
                  </div>
                  <div class="text-xs text-[var(--muted-foreground)]">
                    Etapa actual: <strong class="text-[var(--foreground)]">${esc(STAGE_LABELS[auditLineage.passport.etapaActual] || auditLineage.passport.etapaActual)}</strong>
                    · Lotes de origen: <strong class="font-mono text-[var(--foreground)]">${esc(auditLineage.originLotIds.join(', ') || '—')}</strong>
                    · Tiempo total acumulado en planta: <strong class="font-mono text-[var(--foreground)]">${esc(auditLineage.totalPlantTimeLabel)}</strong>
                  </div>
                </div>
                <div class="flex flex-wrap items-center gap-3 text-xs tabular-nums">
                  <div>Neto: <strong>${fmtLbs(auditLineage.passport.pesos.netoInicialLbs)} lb</strong></div>
                  <div>Disp.: <strong style="color:var(--primary);">${fmtLbs(auditLineage.passport.pesos.disponibleLbs)} lb</strong></div>
                  <div>Merma: <strong style="color:var(--warning);">${fmtLbs(auditLineage.passport.pesos.mermaLbs)} lb</strong></div>
                  <span class="badge ${auditLineage.allCertsValid ? 'badge-success' : 'badge-error'}">${auditLineage.allCertsValid ? 'Certificaciones Vigentes' : 'Certificación Vencida'}</span>
                </div>
              </div>

              <!-- Genealogical Tree -->
              <div class="space-y-2">
                <h3 class="text-xs font-bold uppercase tracking-wide text-[var(--muted-foreground)]">Árbol Genealógico Completo (Clic en cualquier nodo para inspeccionar)</h3>
                ${renderGenealogyTree(auditLineage)}
              </div>

              <!-- Full Chronological Audit Table for this QR -->
              <div class="space-y-2">
                <h3 class="text-xs font-bold uppercase tracking-wide text-[var(--muted-foreground)]">Cadena Cronológica de Eventos Acumulados (${auditLineage.timeline.length} eventos heredados + propios)</h3>
                <div class="overflow-x-auto">
                  <table class="data-table">
                    <thead>
                      <tr><th>Marca de Tiempo</th><th>QR Origen</th><th>Estación / Etapa</th><th>Evento y Detalle</th><th>Usuario / Operario</th><th>Ubicación</th><th>Pesos / Merma</th><th>Hash</th></tr>
                    </thead>
                    <tbody>
                      ${auditLineage.timeline.map(ev => `
                        <tr class="${ev.isCurrentUnit ? 'bg-[color-mix(in_srgb,var(--primary)_5%,transparent)]' : ''}">
                          <td class="font-mono text-xs tabular-nums whitespace-nowrap">${fmtDateTime(ev.timestamp)}</td>
                          <td class="font-mono text-xs"><button type="button" class="qr-chip" onclick="UI.selectAuditQr('${esc(ev.sourceQrId)}')">${esc(ev.sourceQrId)}</button></td>
                          <td class="text-xs"><span class="badge badge-neutral">${esc(STAGE_LABELS[ev.etapa] || ev.etapa)}</span></td>
                          <td class="text-xs"><div class="font-semibold">${esc(ev.accion)}</div><div class="text-[var(--muted-foreground)]">${esc(ev.detalles || '')}</div></td>
                          <td class="text-xs whitespace-nowrap">${esc(ev.operador || '—')}</td>
                          <td class="text-xs font-mono">${esc(ev.ubicacion || '—')}</td>
                          <td class="text-xs tabular-nums whitespace-nowrap">
                            ${fmtLbs(ev.pesoSalidaLbs)} lb${ev.mermaLbs > 0 ? ` <span style="color:var(--warning);">(-${fmtLbs(ev.mermaLbs)})</span>` : ''}
                            ${ev.temperaturaC != null ? `<div class="text-[var(--muted-foreground)]">${ev.temperaturaC} °C</div>` : ''}
                          </td>
                          <td class="font-mono text-xs text-[var(--muted-foreground)]">${esc(ev.hash || '—')}</td>
                        </tr>
                      `).join('')}
                    </tbody>
                  </table>
                </div>
              </div>
            ` : '<div class="surface-subtle p-6 text-center text-xs text-[var(--muted-foreground)]">No existen códigos QR que coincidan con el criterio de búsqueda.</div>'}
          </div>

          <!-- Immutable Hash-Chained Audit Log -->
          <div class="surface-card p-4 space-y-4">
            <div class="flex flex-wrap items-center justify-between gap-3">
              <div class="flex items-center gap-2.5">
                <span class="badge ${chainCheck.ok ? 'badge-success' : 'badge-error'}">${chainCheck.ok ? 'Integridad Verificada' : 'Integridad Alterada'}</span>
                <span class="text-xs text-[var(--muted-foreground)]">${chainCheck.validCount} / ${chainCheck.total} registros encadenados con hash inmutable</span>
              </div>
              <div class="flex flex-wrap items-center gap-2">
                <button type="button" class="btn-secondary text-xs" onclick="UI.runChainVerification()">Verificar Hash</button>
                <button type="button" class="btn-secondary text-xs" onclick="UI.exportFullBackup()">Respaldo JSON</button>
                <label class="btn-secondary text-xs cursor-pointer">Importar JSON<input type="file" accept=".json" class="hidden" onchange="UI.importFullBackup(event)" /></label>
                <button type="button" class="btn-secondary text-xs" style="color:var(--error);" onclick="UI.resetPlantData()">Restablecer Base</button>
              </div>
            </div>
            <div class="flex flex-wrap items-center gap-1.5">
              ${['TODOS', 'INFO', 'VALIDACION', 'ACOSUX'].map(lvl => `
                <button type="button" onclick="UI.setAuditFilter('${lvl}')" class="px-2.5 py-1 rounded-md text-xs font-semibold border ${this.auditFilter === lvl ? 'border-[var(--primary)] bg-[color-mix(in_srgb,var(--primary)_12%,transparent)] text-[var(--primary)]' : 'border-[var(--border)] text-[var(--muted-foreground)]'}">${lvl}</button>
              `).join('')}
            </div>
            <div class="overflow-x-auto">
              <table class="data-table">
                <thead><tr><th>#</th><th>Timestamp</th><th>Nivel / Módulo</th><th>Entidad</th><th>Acción y Detalle</th><th>Hash</th></tr></thead>
                <tbody>
                  ${filteredAudit.map(row => `
                    <tr>
                      <td class="font-mono text-xs text-[var(--muted-foreground)]">${row.seq}</td>
                      <td class="font-mono text-xs tabular-nums whitespace-nowrap">${fmtDateTime(row.timestamp)}</td>
                      <td class="text-xs whitespace-nowrap"><span class="badge ${row.nivel === 'VALIDACION' ? 'badge-error' : row.nivel === 'ACOSUX' ? 'badge-success' : 'badge-neutral'}">${esc(row.nivel)}</span> <span class="text-[var(--muted-foreground)]">${esc(row.modulo)}</span></td>
                      <td class="font-mono text-xs">${state.passports[row.entidad] ? this.qrChip(row.entidad) : esc(row.entidad)}</td>
                      <td class="text-xs"><div class="font-semibold">${esc(row.accion)} <span class="font-normal text-[var(--muted-foreground)]">· ${esc(row.operador)}</span></div><div class="text-[var(--muted-foreground)]">${esc(row.mensaje)}</div></td>
                      <td class="font-mono text-xs text-[var(--muted-foreground)]">${esc(row.hash)}</td>
                    </tr>
                  `).join('')}
                </tbody>
              </table>
            </div>
          </div>
        `}
      `;
    },

    // =======================================================================
    // CUMULATIVE DIGITAL PASSPORT RENDERER ("TARJETA DE TRAZABILIDAD COMPLETA ACUMULADA")
    // =======================================================================
    renderPassportCardHTML(lineage, showFieldAction = false) {
      const p = lineage.passport;
      const qrPayload = `SHRIMPTRACE|${p.qrId}|${p.opId}|${p.etapaActual}`;
      const svgQR = QRGen.toSVG(qrPayload, 136);
      const uniqueOrigins = [];
      const seenOriginKeys = new Set();
      lineage.origins.forEach(o => {
        const k = `${o.lotId}|${o.granja}|${o.piscina}|${o.guiaFicha}`;
        if (!seenOriginKeys.has(k)) { seenOriginKeys.add(k); uniqueOrigins.push(o); }
      });

      const visualStages = [
        { keys: ['RECEPCION'], label: 'Piscina / Recepción' },
        { keys: ['LABORATORIO'], label: 'Laboratorio' },
        { keys: ['BINES'], label: 'Bines QR' },
        { keys: ['PROCESO', 'REPROCESO'], label: 'Proceso / Reproceso' },
        { keys: ['CONGELACION'], label: p.detalleTecnico?.metodoCongelacion === 'SALMUERA' ? 'Salmuera' : 'Túnel / Salmuera' },
        { keys: ['CAMARA_FRIO'], label: 'Cámara de Frío' },
        { keys: ['CONTENEDOR', 'DESPACHADO'], label: 'Contenedor' }
      ];
      const currentLocationText = p.detalleTecnico?.contenedorNum
        ? `Contenedor ${p.detalleTecnico.contenedorNum}`
        : p.detalleTecnico?.ubicacionRack
          ? `${p.detalleTecnico.camara} - ${p.detalleTecnico.ubicacionRack}`
          : p.detalleTecnico?.equipoCongelacion || p.detalleTecnico?.linea || 'Planta';

      return `
        <div class="surface-card p-4 space-y-4">
          <div class="flex flex-wrap items-center justify-between gap-2 pb-2.5 border-b border-[var(--border)]">
            <div>
              <div class="text-xs font-bold uppercase tracking-wide text-[var(--primary)]">Tarjeta de Trazabilidad Completa Acumulada</div>
              <div class="text-xs text-[var(--muted-foreground)]">Ubicación actual: <strong class="text-[var(--foreground)] font-mono">${esc(currentLocationText)}</strong></div>
            </div>
            <div class="flex items-center gap-2">
              <span class="badge badge-info font-mono">Tiempo en planta: ${esc(lineage.totalPlantTimeLabel)}</span>
              <span class="badge badge-neutral font-mono">${lineage.timeline.length} hitos</span>
            </div>
          </div>

          <!-- Visual End-to-End Stage Progress Strip -->
          <div class="grid grid-cols-2 sm:grid-cols-4 lg:grid-cols-7 gap-1.5">
            ${visualStages.map((st, idx) => {
              const isCurrent = st.keys.includes(p.etapaActual);
              const isDone = st.keys.some(k => lineage.stagesReached.has(k)) || (idx <= 2 && lineage.origins.length > 0);
              return `
                <div class="p-2 rounded-lg border text-center text-xs transition-colors ${isCurrent ? 'border-[var(--primary)] bg-[color-mix(in_srgb,var(--primary)_14%,transparent)] font-bold text-[var(--primary)]' : isDone ? 'border-[color-mix(in_srgb,var(--success)_35%,transparent)] bg-[color-mix(in_srgb,var(--success)_9%,transparent)] text-[var(--success)] font-semibold' : 'border-[var(--border)] text-[var(--muted-foreground)] opacity-60'}">
                  <div class="text-[11px] leading-tight">${idx + 1}. ${esc(st.label)}</div>
                </div>
              `;
            }).join('')}
          </div>

          <div class="flex flex-col sm:flex-row gap-4 items-start">
            <div class="p-2 rounded-lg bg-white border border-[var(--border)] shrink-0 shadow-sm">${svgQR}</div>
            <div class="flex-1 min-w-0 space-y-2.5">
              <div class="flex flex-wrap items-center gap-2">
                <span class="font-mono text-base font-bold tracking-tight">${esc(p.qrId)}</span>
                <span class="badge badge-primary">${esc(p.tipo)}</span>
                ${this.statusBadge(p.estado)}
                ${lineage.op && lineage.op.estado === 'EMBARCADA_ACOSUX' ? this.statusBadge('EMBARCADA_ACOSUX') : ''}
                <span class="badge ${lineage.allCertsValid ? (lineage.anyCertWarning ? 'badge-warning' : 'badge-success') : 'badge-error'}">
                  ${lineage.allCertsValid ? (lineage.anyCertWarning ? 'Cert. por vencer' : 'Certificación Vigente') : 'Certificación Vencida'}
                </span>
              </div>

              <div class="grid grid-cols-2 sm:grid-cols-4 gap-2.5 text-xs">
                <div class="surface-subtle p-2"><div class="text-[var(--muted-foreground)]">Orden Prod.</div><div class="font-mono font-bold mt-0.5">${esc(p.opId)}</div></div>
                <div class="surface-subtle p-2"><div class="text-[var(--muted-foreground)]">Etapa Actual</div><div class="font-bold mt-0.5">${esc(STAGE_LABELS[p.etapaActual] || p.etapaActual)}</div></div>
                <div class="surface-subtle p-2"><div class="text-[var(--muted-foreground)]">Peso Inicial / Saldo</div><div class="font-bold tabular-nums mt-0.5">${fmtLbs(p.pesos.netoInicialLbs)} / <span style="color:var(--primary);">${fmtLbs(p.pesos.disponibleLbs)} lb</span></div></div>
                <div class="surface-subtle p-2"><div class="text-[var(--muted-foreground)]">${p.tipo === 'CAJETA' ? 'Cajetas / Present.' : 'Tiempo Acum.'}</div><div class="font-bold tabular-nums mt-0.5">${p.tipo === 'CAJETA' ? `${fmtInt(p.detalleTecnico.cajetasCantidad)} (${p.detalleTecnico.cajetaLbs} lb)` : esc(lineage.totalPlantTimeLabel)}</div></div>
              </div>

              <div class="text-xs text-[var(--muted-foreground)] flex flex-wrap gap-x-4 gap-y-1">
                <span>Línea/Producto: <strong class="text-[var(--foreground)]">${esc(p.detalleTecnico?.presentacion || p.detalleTecnico?.linea || '—')}</strong></span>
                <span>Talla: <strong class="text-[var(--foreground)]">${esc(p.detalleTecnico?.talla || '—')}</strong></span>
                ${p.detalleTecnico?.operario ? `<span>Operario: <strong class="text-[var(--foreground)]">${esc(p.detalleTecnico.operario)}</strong></span>` : ''}
                ${p.detalleTecnico?.fechaEmpaque ? `<span>Empaque: <strong class="font-mono text-[var(--foreground)]">${fmtDateTime(p.detalleTecnico.fechaEmpaque)}</strong></span>` : ''}
                ${p.detalleTecnico?.metodoCongelacion ? `<span>Congelación: <strong class="text-[var(--foreground)]">${esc(p.detalleTecnico.metodoCongelacion)} (${esc(p.detalleTecnico.equipoCongelacion)})</strong></span>` : ''}
                ${p.detalleTecnico?.ubicacionRack ? `<span>Ubicación Frío: <strong class="font-mono text-[var(--foreground)]">${esc(p.detalleTecnico.camara)} - ${esc(p.detalleTecnico.ubicacionRack)}</strong></span>` : ''}
              </div>
            </div>
          </div>

          <div class="grid grid-cols-1 md:grid-cols-2 gap-3 pt-3 border-t border-[var(--border)]">
            <div class="surface-subtle p-3 space-y-1.5">
              <div class="text-xs font-bold text-[var(--muted-foreground)] uppercase tracking-wide">Pesca de Origen Heredada (${uniqueOrigins.length} pesca(s))</div>
              ${uniqueOrigins.map(o => {
                const cv = Engine.checkCertValidity(o.certVigencia);
                return `
                  <div class="text-xs border-b border-[var(--border)] last:border-b-0 pb-1.5 last:pb-0">
                    <div class="font-semibold">${esc(o.granja)} <span class="font-mono text-[var(--muted-foreground)]">(${esc(o.lotId)})</span></div>
                    <div class="text-[var(--muted-foreground)]">Piscina <strong>${esc(o.piscina)}</strong> · ${esc(o.sector)} · Guía <span class="font-mono">${esc(o.guiaFicha)}</span></div>
                    <div class="mt-0.5"><span class="badge ${cv.valid ? (cv.status === 'POR_VENCER' ? 'badge-warning' : 'badge-success') : 'badge-error'}" style="font-size:11px;padding:0 5px;">${esc(o.certificacion)} · Vig. ${esc(o.certVigencia)}</span></div>
                  </div>
                `;
              }).join('') || '<div class="text-xs text-[var(--muted-foreground)]">Sin origen directo vinculado.</div>'}
            </div>

            <div class="surface-subtle p-3 space-y-2">
              <div class="text-xs font-bold text-[var(--muted-foreground)] uppercase tracking-wide">Árbol de Herencia QR (Antecesores / Descendientes)</div>
              <div class="text-xs space-y-1.5">
                <div>
                  <span class="text-[var(--muted-foreground)]">Antecesores directos (${(p.parentLinks || []).length}): </span>
                  ${(p.parentLinks || []).length ? p.parentLinks.map(l => `<button type="button" class="qr-chip mr-1 mb-1" onclick="UI.inspectPassport('${esc(l.qrId)}')">${esc(l.qrId)} (${fmtLbs(l.lbsConsumidas)} lb)</button>`).join('') : '<span class="text-[var(--muted-foreground)]">Bin nacido en Recepción/Laboratorio</span>'}
                </div>
                <div>
                  <span class="text-[var(--muted-foreground)]">Descendientes (${lineage.descendants.length}): </span>
                  ${lineage.descendants.length ? lineage.descendants.map(d => `<button type="button" class="qr-chip mr-1 mb-1" onclick="UI.inspectPassport('${esc(d.qrId)}')">${esc(d.qrId)} → ${esc(STAGE_LABELS[d.etapaActual] || d.etapaActual)}</button>`).join('') : '<span class="text-[var(--muted-foreground)]">Sin etapas posteriores aún</span>'}
                </div>
              </div>
            </div>
          </div>
        </div>

        ${showFieldAction ? `
          <form class="surface-card p-4 space-y-3" onsubmit="UI.submitFieldScanEvent(event, '${esc(p.qrId)}')">
            <h3 class="text-sm font-bold">Registrar Lectura / Control en Piso sobre ${esc(p.qrId)}</h3>
            <div class="grid grid-cols-1 sm:grid-cols-4 gap-3">
              <div class="sm:col-span-2">
                <label class="field-label" for="fld-accion">Acción de Control *</label>
                <select id="fld-accion" class="field-select">
                  <option value="Verificación de Cadena de Frío">Verificación de Cadena de Frío</option>
                  <option value="Inspección de Calidad / Etiqueta Térmica">Inspección de Calidad / Etiqueta Térmica</option>
                  <option value="Transferencia Interna de Planta">Transferencia Interna de Planta</option>
                  <option value="Pre-inspección de Despacho / Exportación">Pre-inspección de Despacho / Exportación</option>
                </select>
              </div>
              <div>
                <label class="field-label" for="fld-temp">Temp. (°C)</label>
                <input id="fld-temp" type="number" step="0.1" class="field-input tabular-nums" value="${p.etapaActual === 'CAMARA_FRIO' || p.etapaActual === 'CONTENEDOR' ? '-19.4' : p.etapaActual === 'CONGELACION' ? '-28.5' : '2.5'}" />
              </div>
              <div>
                <label class="field-label" for="fld-ubic">Ubicación</label>
                <input id="fld-ubic" class="field-input" value="${esc(p.detalleTecnico?.ubicacionRack || p.detalleTecnico?.equipoCongelacion || p.detalleTecnico?.linea || 'Planta')}" />
              </div>
            </div>
            <div class="flex flex-col sm:flex-row gap-2">
              <input id="fld-notas" class="field-input flex-1" placeholder="Observación operativa (ej. Lectura conforme, cadena de frío estable)" />
              <button type="submit" class="btn-primary shrink-0">Anexar Evento al QR</button>
            </div>
          </form>
        ` : ''}

        <div class="surface-card p-4 space-y-3">
          <div class="flex flex-wrap items-center justify-between gap-2">
            <div>
              <h3 class="text-sm font-bold">Cadena Acumulativa de Punta a Punta (Piscina → Etapa Actual)</h3>
              <p class="text-xs text-[var(--muted-foreground)]">Historial completo heredado de Bines/Lotes antecesores y eventos propios</p>
            </div>
            <span class="badge badge-neutral font-mono">${lineage.timeline.length} hitos</span>
          </div>
          <div class="timeline-line space-y-3">
            ${lineage.timeline.map((ev, idx) => `
              <div class="relative">
                <span class="timeline-dot" style="background-color:${STAGE_COLORS[ev.etapa] || 'var(--primary)'};"></span>
                <div class="surface-subtle p-3 space-y-1.5">
                  <div class="flex flex-wrap items-center justify-between gap-2">
                    <div class="flex items-center gap-2 flex-wrap">
                      <span class="badge badge-neutral" style="font-size:11px;">#${idx + 1} · ${esc(STAGE_LABELS[ev.etapa] || ev.etapa)}</span>
                      <span class="font-semibold text-xs">${esc(ev.accion)}</span>
                      ${!ev.isCurrentUnit ? `<span class="badge badge-info" style="font-size:11px;padding:0 6px;">Heredado de ${esc(ev.sourceQrId)}</span>` : ''}
                    </div>
                    <span class="font-mono text-xs tabular-nums text-[var(--muted-foreground)]">${fmtDateTime(ev.timestamp)}</span>
                  </div>
                  <p class="text-xs text-[var(--muted-foreground)]">${esc(ev.detalles)}</p>
                  <div class="flex flex-wrap items-center gap-x-4 gap-y-1 text-xs text-[var(--muted-foreground)] pt-1 border-t border-[var(--border)]">
                    <span>Ubicación: <strong class="text-[var(--foreground)]">${esc(ev.ubicacion)}</strong></span>
                    <span>Responsable: <strong class="text-[var(--foreground)]">${esc(ev.operador)}</strong></span>
                    <span class="tabular-nums">Peso: <strong class="text-[var(--foreground)]">${fmtLbs(ev.pesoEntradaLbs)} → ${fmtLbs(ev.pesoSalidaLbs)} lb</strong>${ev.mermaLbs > 0 ? ` (Merma ${fmtLbs(ev.mermaLbs)} lb)` : ''}</span>
                    ${ev.temperaturaC != null ? `<span class="tabular-nums">Temp: <strong class="text-[var(--foreground)]">${ev.temperaturaC} °C</strong></span>` : ''}
                    <span class="font-mono ml-auto">#${esc(ev.hash)}</span>
                  </div>
                </div>
              </div>
            `).join('')}
          </div>
        </div>
      `;
    },

    openThermalModal(qrId) {
      const lin = Engine.resolveFullLineage(qrId);
      if (!lin) return;
      this.thermalQrId = qrId;
      const p = lin.passport;
      const op = lin.op;
      const qrPayload = `SHRIMPTRACE|${p.qrId}|${p.opId}|${p.etapaActual}`;
      const qrSvg = QRGen.toSVG(qrPayload, 146);
      const originsUnique = [...new Set(lin.origins.map(o => `${o.granja.split(' ')[0]} ${o.piscina} (${o.lotId})`))].join(' · ') || 'Planta';
      const certsUnique = [...new Set(lin.certChecks.map(c => c.certificacion))].join(', ') || 'Estándar';

      document.getElementById('thermal-modal-content').innerHTML = `
        <div id="thermal-print-area" class="thermal-sheet p-4 space-y-3">
          <div class="flex items-center justify-between border-b-2 border-slate-900 pb-2">
            <div>
              <div class="text-xs font-extrabold tracking-wide uppercase">${esc(state.meta.empresa)}</div>
              <div class="text-[11px] text-slate-600">SHRIMPTRACE ERP/MES · RUC ${esc(state.meta.ruc)}</div>
            </div>
            <span class="px-2 py-0.5 text-xs font-bold border border-slate-900 rounded">${esc(certsUnique)}</span>
          </div>

          <div class="flex gap-4 items-center">
            <div class="shrink-0 border border-slate-900 p-1 bg-white">${qrSvg}</div>
            <div class="flex-1 min-w-0 space-y-1 text-xs">
              <div class="text-base font-extrabold tracking-tight">${esc(p.qrId)}</div>
              <div><strong>OP:</strong> ${esc(p.opId)} ${op ? `· ${esc(op.cliente)}` : ''}</div>
              <div><strong>PRODUCTO:</strong> ${esc(p.detalleTecnico?.presentacion || p.detalleTecnico?.linea || p.tipo)}</div>
              <div><strong>TALLA:</strong> ${esc(p.detalleTecnico?.talla || '—')}  |  <strong>PESO NETO:</strong> ${fmtLbs(p.pesos.netoInicialLbs)} lbs</div>
              ${p.tipo === 'CAJETA' ? `<div><strong>EMPAQUE:</strong> ${fmtInt(p.detalleTecnico.cajetasCantidad)} cajas × ${p.detalleTecnico.cajetaLbs} lbs (${fmtInt(p.detalleTecnico.mastersEquivalentes || 0)} Masters)</div>` : ''}
              <div><strong>FECHA / OP:</strong> ${fmtDateTime(p.detalleTecnico?.fechaEmpaque || p.eventos[p.eventos.length - 1]?.timestamp)} · ${esc(p.detalleTecnico?.operario || p.eventos[p.eventos.length - 1]?.operador || 'Planta')}</div>
            </div>
          </div>

          <div class="border-t border-slate-900 pt-2 text-[11px] flex flex-wrap justify-between gap-1">
            <span><strong>ORIGEN HEREDADO:</strong> ${esc(originsUnique.slice(0, 68))}</span>
            <span><strong>CADENA:</strong> ${lin.timeline.length} HITOS VERIFICADOS</span>
          </div>
        </div>
      `;

      document.getElementById('thermal-modal-actions').innerHTML = `
        <button type="button" class="btn-secondary text-xs" onclick="UI.downloadQRLabel('${esc(qrId)}')">Descargar SVG</button>
        <button type="button" class="btn-primary text-xs" onclick="window.print()">${ICONS.printer} Imprimir Etiqueta Térmica</button>
      `;
      document.getElementById('thermal-modal').classList.remove('hidden');
    },

    closeThermalModal() {
      this.thermalQrId = null;
      document.getElementById('thermal-modal')?.classList.add('hidden');
    },

    openPassportDrawer(qrId) {
      if (!state.passports[qrId]) return;
      this.drawerQrId = qrId;
      document.getElementById('passport-drawer').classList.remove('hidden');
      this.renderPassportDrawerContent(qrId);
    },

    inspectPassport(qrId) {
      if (this.activeModule === 'terminal' && !this.drawerQrId) this.selectTerminalQR(qrId);
      else this.openPassportDrawer(qrId);
    },

    renderPassportDrawerContent(qrId) {
      const lineage = Engine.resolveFullLineage(qrId);
      if (!lineage) return;
      document.getElementById('passport-drawer-header').innerHTML = `
        <div class="min-w-0">
          <div class="text-xs font-semibold text-[var(--muted-foreground)] uppercase">Pasaporte Digital Vivo</div>
          <div class="font-mono font-bold text-sm truncate">${esc(qrId)} · ${esc(STAGE_LABELS[lineage.passport.etapaActual] || lineage.passport.etapaActual)}</div>
        </div>
        <div class="flex items-center gap-2 shrink-0">
          <button type="button" class="btn-secondary text-xs py-1.5" onclick="UI.openThermalModal('${esc(qrId)}')">${ICONS.printer} Térmica</button>
          <button type="button" class="btn-secondary text-xs py-1.5" onclick="UI.openInTerminal('${esc(qrId)}')">Terminal</button>
          <button type="button" class="p-1.5 rounded-lg border border-[var(--border)] text-[var(--muted-foreground)] hover:text-[var(--foreground)]" onclick="UI.closePassportDrawer()" aria-label="Cerrar">
            <svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M18 6 6 18M6 6l12 12"/></svg>
          </button>
        </div>
      `;
      document.getElementById('passport-drawer-body').innerHTML = this.renderPassportCardHTML(lineage, false);
    },

    closePassportDrawer() {
      this.drawerQrId = null;
      document.getElementById('passport-drawer')?.classList.add('hidden');
    },

    openInTerminal(qrId) {
      this.closePassportDrawer();
      this.terminalSelectedQr = qrId;
      this.navigate('terminal');
    },

    downloadQRLabel(qrId) {
      const lin = Engine.resolveFullLineage(qrId);
      if (!lin) return;
      const p = lin.passport;
      const qrSvg = QRGen.toSVG(`SHRIMPTRACE|${p.qrId}|${p.opId}|${p.etapaActual}`, 172).replace('<svg ', '<svg x="18" y="46" ');
      const originsTxt = [...new Set(lin.origins.map(o => `${o.granja.split(' ')[0]} ${o.piscina}`))].join(' / ') || 'Planta';
      const boxesLine = p.tipo === 'CAJETA' ? `Cajas: ${fmtInt(p.detalleTecnico.cajetasCantidad)} x ${p.detalleTecnico.cajetaLbs} lbs` : `Etapa: ${STAGE_LABELS[p.etapaActual] || p.etapaActual}`;
      const labelSvg = `
        <svg xmlns="http://www.w3.org/2000/svg" width="520" height="236" viewBox="0 0 520 236">
          <rect width="520" height="236" fill="#ffffff" stroke="#0f172a" stroke-width="2" rx="8"/>
          <rect x="0" y="0" width="520" height="36" fill="#0f172a" rx="6"/>
          <text x="16" y="23" font-family="Arial, sans-serif" font-size="14" font-weight="bold" fill="#ffffff">SHRIMPTRACE ERP/MES — ETIQUETA TÉRMICA DE TRAZABILIDAD</text>
          ${qrSvg}
          <text x="208" y="68" font-family="monospace" font-size="18" font-weight="bold" fill="#0f172a">${esc(p.qrId)}</text>
          <text x="208" y="92" font-family="Arial, sans-serif" font-size="12" fill="#334155">OP: ${esc(p.opId)}  |  Talla: ${esc(p.detalleTecnico?.talla || '-')}</text>
          <text x="208" y="114" font-family="Arial, sans-serif" font-size="12" fill="#334155">Producto: ${esc((p.detalleTecnico?.presentacion || p.detalleTecnico?.linea || '-').slice(0, 38))}</text>
          <text x="208" y="136" font-family="Arial, sans-serif" font-size="12" fill="#0f172a" font-weight="bold">Peso Neto: ${fmtLbs(p.pesos.netoInicialLbs)} lb  |  ${esc(boxesLine)}</text>
          <text x="208" y="158" font-family="Arial, sans-serif" font-size="11" fill="#475569">Origen: ${esc(originsTxt.slice(0, 44))}</text>
          <text x="208" y="180" font-family="Arial, sans-serif" font-size="11" fill="#475569">Operario: ${esc((p.detalleTecnico?.operario || 'Planta').slice(0, 26))} · Hitos: ${lin.timeline.length}</text>
          <text x="208" y="208" font-family="monospace" font-size="10" fill="#64748b">${esc(state.meta.empresa)} · RUC ${esc(state.meta.ruc)}</text>
        </svg>
      `.trim();
      const blob = new Blob([labelSvg], { type: 'image/svg+xml;charset=utf-8' });
      const url = URL.createObjectURL(blob);
      const a = document.createElement('a');
      a.href = url;
      a.download = `Etiqueta_Termica_${p.qrId}.svg`;
      a.click();
      setTimeout(() => URL.revokeObjectURL(url), 1000);
      this.toast(`Etiqueta térmica ${p.qrId}.svg descargada.`, 'success');
    },

    // =======================================================================
    // INTERACTIVE HANDLERS FOR MODULE 2 (OP, LLEGADA, LAB -> BINES)
    // =======================================================================
    updateOPBoxPreview() {
      const lbs = Number(document.getElementById('op-meta')?.value || 0);
      const caj = Number(document.getElementById('op-cajeta')?.value || 2);
      const el = document.getElementById('op-box-preview');
      if (el) el.textContent = `${fmtInt(Math.floor(lbs / caj))} cajetas (${caj} lbs)`;
    },

    async submitCreateOP(e) {
      e.preventDefault();
      const res = await Engine.createOP({
        id: document.getElementById('op-id').value,
        cliente: document.getElementById('op-cliente').value,
        destino: document.getElementById('op-destino').value,
        fechaEntrega: document.getElementById('op-fecha').value,
        producto: document.getElementById('op-prod').value,
        tallaObjetivo: document.getElementById('op-talla').value,
        librasMeta: document.getElementById('op-meta').value,
        presentacionCajetaLbs: document.getElementById('op-cajeta').value,
        certificacionRequerida: document.getElementById('op-cert').value
      });
      if (!res.ok) return this.toast(res.error, 'error');
      this.toast(`Orden ${res.op.id} creada (${fmtLbs(res.op.librasMeta)} lb · ${fmtInt(res.op.cajetasMeta)} cajetas de ${res.op.presentacionCajetaLbs} lbs).`, 'success');
      this.render();
    },

    updateRecDiffPreview() {
      const rem = Number(document.getElementById('rl-rem')?.value || 0);
      const rec = Number(document.getElementById('rl-rec')?.value || 0);
      const diff = rem - rec;
      const pct = rem > 0 ? ((Math.abs(diff) / rem) * 100).toFixed(1) : '0.0';
      const el = document.getElementById('rl-diff-preview');
      if (el) el.textContent = `${diff > 0 ? '-' : '+'}${fmtLbs(Math.abs(diff))} lb (${pct}%)`;
    },

    async submitReceptionLot(e) {
      e.preventDefault();
      const res = await Engine.registerReceptionLot({
        opId: document.getElementById('rl-op').value,
        lotId: document.getElementById('rl-lotid').value,
        granja: document.getElementById('rl-granja').value,
        codigoINP: document.getElementById('rl-inp').value,
        piscina: document.getElementById('rl-piscina').value,
        sector: document.getElementById('rl-sector').value,
        guiaFicha: document.getElementById('rl-guia').value,
        certificacion: document.getElementById('rl-cert').value,
        certCodigo: document.getElementById('rl-certcod').value,
        certVigencia: document.getElementById('rl-certvig').value,
        librasRemitidas: document.getElementById('rl-rem').value,
        librasRecibidas: document.getElementById('rl-rec').value,
        gramajeG: document.getElementById('rl-gram').value,
        metabisulfitoPpm: document.getElementById('rl-ppm').value,
        temperaturaC: document.getElementById('rl-temp').value,
        placaVehiculo: document.getElementById('rl-placa').value
      });
      if (!res.ok) return this.toast(res.error, 'error');
      this.selectedLabLotId = res.lot.lotId;
      if (res.warning) this.toast(`Lote ${res.lot.lotId} registrado con alerta: ${res.warning}`, 'warning');
      else this.toast(`Lote ${res.lot.lotId} recibido (${fmtLbs(res.lot.librasRecibidas)} lb) y enviado a cola de Laboratorio.`, 'success');
      this.setSubTab('recepcion', 'laboratorio');
    },

    openLabForLot(lotId) {
      this.selectedLabLotId = lotId;
      this.setSubTab('recepcion', 'laboratorio');
    },

    selectLabLot(lotId) {
      this.selectedLabLotId = lotId;
      this.render();
    },

    updateLabBinSplitPreview() {
      const lotId = document.getElementById('lab-lot-select')?.value;
      const lot = state.receptionLots.find(l => l.lotId === lotId);
      const box = document.getElementById('lab-split-preview');
      if (!lot || !box) return;
      const w = Math.max(1, Number(document.getElementById('lab-binweight')?.value || 1000));
      const full = Math.floor(lot.librasRecibidas / w);
      const rem = Number((lot.librasRecibidas - full * w).toFixed(1));
      const totalBins = full + (rem > 0 ? 1 : 0);
      const firstId = `BIN-${lot.lotId}-01`;
      const lastId = `BIN-${lot.lotId}-${String(totalBins).padStart(2, '0')}`;
      box.innerHTML = `
        <div class="font-semibold text-[var(--foreground)]">Nacimiento automático de QRs al aprobar: <span style="color:var(--primary);">${totalBins} Bines</span></div>
        <div class="text-[var(--muted-foreground)]">Rango generado: <strong class="font-mono text-[var(--foreground)]">${esc(firstId)}</strong> a <strong class="font-mono text-[var(--foreground)]">${esc(lastId)}</strong> (${full} bines de ${fmtLbs(w)} lb${rem > 0 ? ` + 1 bin remanente de ${fmtLbs(rem)} lb` : ''}).</div>
      `;
    },

    async submitLabEvaluation(e) {
      e.preventDefault();
      const lotId = document.getElementById('lab-lot-select')?.value;
      const res = await Engine.evaluateReceptionLot({
        lotId,
        gramajeFinalG: document.getElementById('lab-gram').value,
        tallaResultante: document.getElementById('lab-talla').value,
        metabisulfitoFinalPpm: document.getElementById('lab-ppm').value,
        texturaFirmePct: document.getElementById('lab-firmeza').value,
        mudaPct: document.getElementById('lab-muda').value,
        colorEscala: document.getElementById('lab-color').value,
        temperaturaFinalC: document.getElementById('lab-temp').value,
        pesoPorBinLbs: document.getElementById('lab-binweight').value,
        analista: document.getElementById('lab-analista').value,
        observaciones: document.getElementById('lab-obs').value,
        dictamen: 'APROBADO'
      });
      if (!res.ok) return this.toast(res.error, 'error');
      if (res.rejected) {
        this.toast(res.autoBlocked || `Lote ${lotId} rechazado y bloqueado automáticamente.`, 'error');
        this.render();
      } else {
        this.binFilterLot = lotId;
        this.toast(`Lote ${lotId} aprobado: nacieron ${res.createdBins.length} Bines QR (${res.createdBins[0].qrId} .. ${res.createdBins[res.createdBins.length - 1].qrId}).`, 'success');
        this.setSubTab('recepcion', 'bines');
      }
    },

    async rejectLabLot(lotId) {
      const res = await Engine.evaluateReceptionLot({
        lotId,
        gramajeFinalG: document.getElementById('lab-gram')?.value || 0,
        tallaResultante: document.getElementById('lab-talla')?.value || '30/40',
        metabisulfitoFinalPpm: document.getElementById('lab-ppm')?.value || 0,
        texturaFirmePct: document.getElementById('lab-firmeza')?.value || 0,
        mudaPct: document.getElementById('lab-muda')?.value || 0,
        colorEscala: document.getElementById('lab-color')?.value || 'A4',
        temperaturaFinalC: document.getElementById('lab-temp')?.value || 4,
        pesoPorBinLbs: 0,
        analista: document.getElementById('lab-analista')?.value || state.meta.operadorActivo,
        observaciones: document.getElementById('lab-obs')?.value || 'Rechazado por Laboratorio de Control de Calidad.',
        dictamen: 'RECHAZADO'
      });
      if (!res.ok) return this.toast(res.error, 'error');
      this.toast(`Lote ${lotId} RECHAZADO y bloqueado automáticamente. No se emitieron Bines.`, 'warning');
      this.render();
    },

    viewBinsForLot(lotId) {
      this.binFilterLot = lotId;
      this.setSubTab('recepcion', 'bines');
    },

    setBinFilterLot(lotId) {
      this.binFilterLot = lotId;
      this.render();
    },

    // =======================================================================
    // INTERACTIVE HANDLERS FOR MODULE 3 (PROCESO, REPROCESO, CAJETAS)
    // =======================================================================
    setPackMode(mode) {
      this.packMode = mode;
      this.render();
    },

    syncOPDefaultsOnPack() {
      const opId = document.getElementById('tr-op')?.value;
      const op = state.ordenesProduccion.find(o => o.id === opId);
      if (!op) return;
      const lEl = document.getElementById('tr-linea');
      const tEl = document.getElementById('tr-talla');
      const cEl = document.getElementById('tr-cajeta');
      if (lEl) lEl.value = op.producto;
      if (tEl) tEl.value = op.tallaObjetivo;
      if (cEl) cEl.value = String(op.presentacionCajetaLbs);
      this.packCajetaLbs = op.presentacionCajetaLbs;
      this.recalcTransformPreview();
    },

    fillAllSourceLbs(qrId, maxLbs) {
      const inp = document.querySelector(`[data-tr-src="${qrId}"]`);
      if (inp) {
        inp.value = maxLbs;
        this.recalcTransformPreview(true);
      }
    },

    syncTransformFreezeEquip() {
      const metodo = document.getElementById('tr-metodo')?.value;
      const eq = document.getElementById('tr-equipo');
      if (!eq) return;
      eq.innerHTML = metodo === 'SALMUERA'
        ? `<option value="Salmuera Continua #1">Salmuera Continua #1 (-15 °C)</option><option value="Salmuera Continua #2">Salmuera Continua #2 (-15 °C)</option>`
        : `<option value="Túnel Aire Forzado #1">Túnel Aire Forzado #1 (-29 °C)</option><option value="Túnel Aire Forzado #2">Túnel Aire Forzado #2 (-28 °C)</option><option value="Túnel IQF Espiral #3">Túnel IQF Espiral #3 (-32 °C)</option>`;
    },

    recalcTransformPreview(autoSuggestOut = false) {
      let totalIn = 0;
      let hasOver = false;
      document.querySelectorAll('[data-tr-src]').forEach(el => {
        const val = Math.max(0, Number(el.value || 0));
        const max = Number(el.getAttribute('data-tr-max') || 0);
        if (val > max + 0.0001) { el.classList.add('input-error'); hasOver = true; }
        else el.classList.remove('input-error');
        totalIn += val;
      });

      const outEl = document.getElementById('tr-out');
      if (autoSuggestOut && outEl && totalIn > 0) {
        const linea = document.getElementById('tr-linea')?.value || 'Entero';
        const estRatio = linea === 'Entero' ? 0.96 : (linea === 'Descabezado' || linea === 'Cola' || linea === 'Bloque') ? 0.65 : 0.60;
        const caj = Number(document.getElementById('tr-cajeta')?.value || 2);
        const suggested = Math.floor((totalIn * estRatio) / caj) * caj;
        if (!outEl.value || Number(outEl.value) === 0) outEl.value = Math.max(caj, suggested);
      }

      const outLbs = Math.max(0, Number(outEl?.value || 0));
      const cajetaLbs = Number(document.getElementById('tr-cajeta')?.value || 2);
      const merma = Math.max(0, totalIn - outLbs);
      const yld = totalIn > 0 && outLbs > 0 ? ((outLbs / totalIn) * 100).toFixed(1) + '%' : '—';
      const boxes = Math.floor(outLbs / cajetaLbs);
      const rem = Number((outLbs - boxes * cajetaLbs).toFixed(1));
      const masters = Math.ceil(boxes / 10);

      const elIn = document.getElementById('tr-prev-in');
      const elY = document.getElementById('tr-prev-yield');
      const elB = document.getElementById('tr-prev-boxes');
      const elM = document.getElementById('tr-prev-masters');
      if (elIn) { elIn.textContent = fmtLbs(totalIn) + ' lb'; elIn.style.color = hasOver ? 'var(--error)' : 'inherit'; }
      if (elY) elY.textContent = totalIn > 0 ? `${yld} / ${fmtLbs(merma)} lb` : '—';
      if (elB) elB.textContent = `${fmtInt(boxes)} cajas (${cajetaLbs} lb)${rem > 0 ? ` +${rem}lb` : ''}`;
      if (elM) elM.textContent = `${fmtInt(masters)} Masters`;
    },

    async submitTransformOrPack(e) {
      e.preventDefault();
      const allocations = [];
      document.querySelectorAll('[data-tr-src]').forEach(el => {
        const val = Number(el.value || 0);
        if (val > 0) allocations.push({ qrId: el.getAttribute('data-tr-src'), lbs: val });
      });
      const res = await Engine.executeTransformationOrPacking({
        mode: this.packMode,
        opId: document.getElementById('tr-op').value,
        qrId: document.getElementById('tr-qrid').value,
        allocations,
        linea: document.getElementById('tr-linea').value,
        talla: document.getElementById('tr-talla').value,
        outputLbs: document.getElementById('tr-out').value,
        cajetaLbs: document.getElementById('tr-cajeta').value,
        operario: document.getElementById('tr-operario').value,
        fechaEmpaque: document.getElementById('tr-fecha').value,
        metodoCongelacion: document.getElementById('tr-metodo')?.value || 'TUNEL',
        equipoCongelacion: document.getElementById('tr-equipo')?.value || 'Túnel Aire Forzado #1',
        glaseoPct: document.getElementById('tr-glaseo')?.value || 10
      });
      if (!res.ok) return this.toast(res.error, 'error');
      if (res.mode === 'EMPAQUE_CAJETAS') {
        const p = res.passport;
        this.toast(`QR ${p.qrId} generado: ${fmtInt(p.detalleTecnico.cajetasCantidad)} cajetas de ${p.detalleTecnico.cajetaLbs} lbs con herencia completa.`, 'success');
        this.render();
        this.openThermalModal(p.qrId);
      } else {
        this.toast(`Lote WIP ${res.passport.qrId} registrado en línea ${res.passport.detalleTecnico.linea} (${res.passport.pesos.rendimientoPct}%).`, 'success');
        this.render();
      }
    },

    recalcReworkPreview() {
      const inp = Math.max(0, Number(document.getElementById('rep-in')?.value || 0));
      const out = Math.max(0, Number(document.getElementById('rep-out')?.value || 0));
      const merma = Math.max(0, inp - out);
      const recPct = inp > 0 ? ((out / inp) * 100).toFixed(1) : '0.0';
      const mermaPct = inp > 0 ? ((merma / inp) * 100).toFixed(1) : '0.0';
      const rEl = document.getElementById('rep-prev-rec');
      const mEl = document.getElementById('rep-prev-merma');
      if (rEl) rEl.textContent = `${recPct}%`;
      if (mEl) mEl.textContent = `${fmtLbs(merma)} lb (${mermaPct}%)`;
    },

    async submitReworkLot(e) {
      e.preventDefault();
      const res = await Engine.createReworkLot({
        sourceQrId: document.getElementById('rep-src').value,
        inputLbs: document.getElementById('rep-in').value,
        outputLbs: document.getElementById('rep-out').value,
        lineaDestino: document.getElementById('rep-linea').value,
        nuevaTalla: document.getElementById('rep-talla').value,
        motivo: document.getElementById('rep-motivo').value,
        operario: document.getElementById('rep-op').value
      });
      if (!res.ok) return this.toast(res.error, 'error');
      this.toast(`Reproceso ${res.passport.qrId} registrado (${res.passport.pesos.rendimientoPct}% recup. · Merma ${fmtLbs(res.passport.pesos.mermaLbs)} lb).`, 'success');
      this.render();
    },

    async finishFreezing(qrId) {
      const cam = document.getElementById(`frz-cam-${qrId}`)?.value || 'Cámara 1 (-19.5 °C)';
      const rack = document.getElementById(`frz-rack-${qrId}`)?.value || 'C1-R03-A1';
      const temp = document.getElementById(`frz-temp-${qrId}`)?.value || '-19.2';
      const res = await Engine.transferToColdRoom(qrId, cam, rack, temp);
      if (!res.ok) return this.toast(res.error, 'error');
      this.toast(`${qrId} transferido a ${cam} (${rack}) y encolado a Acosux.`, 'success');
      this.render();
    },

    // --- TERMINAL (5 STATIONS) / FRIO (4 FILTERS + DISPATCH SCANNER) / ACOSUX HANDLERS ---
    selectTerminalQR(qrId) { this.terminalSelectedQr = qrId; playBeep(true); this.render(); },

    setTerminalStation(stationId) {
      this.terminalStation = stationId;
      this.render();
    },

    collectStationContext() {
      return {
        stationId: this.terminalStation,
        operario: document.getElementById('term-operario')?.value || this.terminalOperator,
        ubicacion: document.getElementById('st-ubic')?.value || '',
        equipo: document.getElementById('st-equipo')?.value || '',
        camara: document.getElementById('st-camara')?.value || 'Cámara 2',
        estante: document.getElementById('st-estante')?.value || '',
        containerQrId: document.getElementById('st-cnt')?.value || '',
        temperaturaC: document.getElementById('st-temp')?.value,
        notas: document.getElementById('st-notas')?.value || ''
      };
    },

    inspectTypedQR() {
      const raw = (document.getElementById('term-qr-input')?.value || '').trim().toUpperCase();
      if (!raw) return;
      const token = raw.includes('|') ? raw.split('|')[1] : raw;
      const found = state.passports[token] || Object.values(state.passports).find(p =>
        p.qrId.toUpperCase().includes(token) || (p.lotId || '').toUpperCase() === token ||
        (p.origen?.guiaFicha || '').toUpperCase() === token || (p.detalleTecnico?.contenedorNum || '').toUpperCase() === token
      );
      if (found) {
        this.terminalSelectedQr = found.qrId;
        playBeep(true);
        this.toast(`Expediente ${found.qrId} consultado (${STAGE_LABELS[found.etapaActual] || found.etapaActual}).`, 'success');
        this.render();
      } else {
        playBeep(false);
        this.toast(`Código QR "${token}" no encontrado en planta.`, 'error');
      }
    },

    async submitStationScan(e) {
      if (e && e.preventDefault) e.preventDefault();
      const qrCode = document.getElementById('term-qr-input')?.value || '';
      const ctx = this.collectStationContext();
      const res = await Engine.processStationScan({ qrCode, ...ctx });
      if (!res.ok) {
        playBeep(false);
        return this.toast(res.error, 'error');
      }
      this.terminalSelectedQr = res.passport.qrId;
      playBeep(true);
      this.toast(res.message || `Escaneo registrado en ${res.station.code} para ${res.passport.qrId}.`, 'success');
      this.render();
    },

    async quickScanInStation(qrId) {
      const ctx = this.collectStationContext();
      const res = await Engine.processStationScan({ qrCode: qrId, ...ctx });
      if (!res.ok) {
        playBeep(false);
        return this.toast(res.error, 'error');
      }
      this.terminalSelectedQr = res.passport.qrId;
      playBeep(true);
      this.toast(res.message || `${qrId} escaneado en ${res.station.code}.`, 'success');
      this.render();
    },

    async startCameraScanner() {
      const box = document.getElementById('camera-box');
      const video = document.getElementById('camera-video');
      if (!navigator.mediaDevices?.getUserMedia) return this.toast('Cámara no disponible en este entorno. Use lector USB o Escaneo Rápido.', 'warning');
      try {
        this.cameraStream = await navigator.mediaDevices.getUserMedia({ video: { facingMode: 'environment' } });
        video.srcObject = this.cameraStream;
        box.classList.remove('hidden');
        if ('BarcodeDetector' in window) {
          const detector = new window.BarcodeDetector({ formats: ['qr_code'] });
          const loop = async () => {
            if (!this.cameraStream) return;
            try {
              const codes = await detector.detect(video);
              if (codes.length && codes[0].rawValue) {
                document.getElementById('term-qr-input').value = codes[0].rawValue;
                this.stopCamera();
                this.submitStationScan({ preventDefault: () => {} });
                return;
              }
            } catch (_) {}
            requestAnimationFrame(loop);
          };
          requestAnimationFrame(loop);
        }
      } catch (_) {
        this.toast('Permiso de cámara no concedido. Use pistola USB o Escaneo Rápido.', 'warning');
      }
    },

    stopCamera() {
      if (this.cameraStream) { this.cameraStream.getTracks().forEach(t => t.stop()); this.cameraStream = null; }
      document.getElementById('camera-box')?.classList.add('hidden');
    },

    setFrioFilterCamara(cam) { this.frioFilterCamara = cam; this.render(); },
    clearFrioFilters() {
      this.frioFilterCamara = 'TODAS';
      this.frioFilterEstante = '';
      this.frioFilterOp = 'TODAS';
      this.frioFilterTalla = 'TODAS';
      this.frioFilterLot = 'TODOS';
      this.render();
    },

    startDispatchForOP(opId) {
      this.dispatchTargetOpId = opId;
      this.setSubTab('frio', 'contenedores');
    },

    async submitOpenContainerShell(e) {
      e.preventDefault();
      const res = await Engine.createContainerShell({
        opId: document.getElementById('dc-op').value,
        contenedorNum: document.getElementById('dc-num').value,
        naviera: document.getElementById('dc-naviera').value,
        puertoDestino: document.getElementById('dc-puerto').value,
        selloNaviero: document.getElementById('dc-sello').value,
        selloAduana: document.getElementById('dc-aduana').value,
        tempSetpointC: document.getElementById('dc-temp').value
      });
      if (!res.ok) return this.toast(res.error, 'error');
      this.dispatchActiveContainerQr = res.passport.qrId;
      this.toast(`Contenedor ${res.passport.detalleTecnico.contenedorNum} abierto (${res.passport.qrId}). Escanee las cajetas salientes de Cámara.`, 'success');
      this.render();
    },

    async submitDispatchScan(e, containerQrId) {
      e.preventDefault();
      const raw = (document.getElementById('dc-scan-qr')?.value || '').trim().toUpperCase();
      if (!raw) return;
      const token = raw.includes('|') ? raw.split('|')[1] : raw;
      await this.scanCajetaIntoContainer(containerQrId, token);
    },

    async scanCajetaIntoContainer(containerQrId, cajetaQrId) {
      const res = await Engine.processStationScan({
        qrCode: cajetaQrId,
        stationId: 'EST_4',
        containerQrId,
        operario: this.terminalOperator
      });
      if (!res.ok) {
        playBeep(false);
        return this.toast(res.error, 'error');
      }
      playBeep(true);
      this.toast(res.message, 'success');
      this.render();
    },

    async dispatchContainer(qrId) {
      const res = await Engine.dispatchContainer(qrId, true);
      if (!res.ok) return this.toast(res.error, 'error');
      playBeep(true);
      const opTxt = (res.markedOps || []).length ? ` · OP ${res.markedOps.join(', ')} marcada como "Embarcada - Lista para Acosux"` : '';
      this.toast(`Contenedor ${res.passport.detalleTecnico.contenedorNum} sellado y despachado${opTxt}.`, 'success');
      this.render();
    },

    openReconcileOP(opId) {
      this.acosuxReconcileOpId = opId;
      this.navigate('acosux', 'conciliacion');
    },
    selectAuditQr(qrId) {
      this.acosuxAuditQr = qrId;
      this.render();
    },
    inspectQrInAuditor(qrId) {
      this.acosuxAuditQr = qrId;
      this.acosuxAuditSearch = '';
      this.navigate('acosux', 'auditoria');
    },

    openAcosuxModal(opId) {
      this.acosuxModalOpId = opId;
      this.renderAcosuxModalContent(opId);
      document.getElementById('acosux-modal')?.classList.remove('hidden');
    },
    closeAcosuxModal() {
      this.acosuxModalOpId = null;
      document.getElementById('acosux-modal')?.classList.add('hidden');
    },
    renderAcosuxModalContent(opId) {
      const sum = Engine.buildAcosuxBillingSummary(opId);
      if (!sum) return;
      const header = document.getElementById('acosux-modal-header');
      const body = document.getElementById('acosux-modal-body');
      const actions = document.getElementById('acosux-modal-actions');
      if (!header || !body || !actions) return;

      const op = sum.op;
      const r = sum.reconciliation;
      const isSent = op.estado === 'ENVIADO_ACOSUX';
      const canSend = op.estado === 'EMBARCADA_ACOSUX' && r.cuadreExacto && sum.allCertsValid;

      header.innerHTML = `
        <div>
          <div class="flex flex-wrap items-center gap-2">
            <h2 class="text-sm font-bold">Integración Contable Acosux ERP — Resumen Consolidado para Facturación</h2>
            ${this.statusBadge(op.estado)}
          </div>
          <p class="text-xs text-[var(--muted-foreground)] mt-0.5">Empresa ${esc(state.meta.codEmpresaAcosux)} · RUC ${esc(state.meta.ruc)} · OP <strong class="font-mono text-[var(--foreground)]">${esc(op.id)}</strong></p>
        </div>
        <button type="button" class="p-1.5 rounded-lg border border-[var(--border)] text-[var(--muted-foreground)] hover:text-[var(--foreground)]" onclick="UI.closeAcosuxModal()" aria-label="Cerrar">
          <svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M18 6 6 18M6 6l12 12"/></svg>
        </button>
      `;

      body.innerHTML = `
        ${isSent ? `
          <div class="p-3.5 rounded-lg text-xs space-y-1" style="background-color:color-mix(in srgb, var(--success) 10%, var(--card)); border:1px solid color-mix(in srgb, var(--success) 35%, transparent);">
            <div class="font-bold text-sm" style="color:var(--success);">Enviado a Acosux — Listo para Facturar</div>
            <div class="flex flex-wrap gap-x-4 gap-y-1">
              <span>Comprobante Acosux: <strong class="font-mono text-[var(--foreground)]">${esc(op.acosuxComprobante)}</strong></span>
              <span>Fecha Transmisión: <strong class="font-mono text-[var(--foreground)]">${fmtDateTime(op.acosuxEnviadoEn)}</strong></span>
              <span>Sello de Auditoría: <strong class="font-mono text-[var(--foreground)]">${esc(op.acosuxSelloAuditoria)}</strong></span>
            </div>
          </div>
        ` : ''}

        <!-- Client, Order, Container & Seals Metadata -->
        <div class="grid grid-cols-1 md:grid-cols-2 gap-3">
          <div class="surface-subtle p-3.5 space-y-1.5 text-xs">
            <div class="font-bold text-[var(--muted-foreground)] uppercase tracking-wide">Datos Comerciales y Orden</div>
            <div>Cliente Exportación: <strong class="text-[var(--foreground)]">${esc(op.cliente)}</strong></div>
            <div>N.º OP / Destino: <strong class="font-mono text-[var(--foreground)]">${esc(op.id)}</strong> · ${esc(op.destino)}</div>
            <div>Producto / Presentación: <strong class="text-[var(--foreground)]">${esc(op.productoTalla)}</strong> (Caja ${op.presentacionCajetaLbs} lbs)</div>
            <div>Certificación Exigida: <span class="badge ${sum.allCertsValid ? 'badge-success' : 'badge-error'}">${esc(op.certificacionRequerida)} · ${sum.allCertsValid ? 'Vigente' : 'Vencida'}</span></div>
          </div>
          <div class="surface-subtle p-3.5 space-y-1.5 text-xs">
            <div class="font-bold text-[var(--muted-foreground)] uppercase tracking-wide">Contenedor Reefer y Precintos</div>
            ${sum.containers.length ? sum.containers.map(c => `
              <div>N.º Contenedor: <strong class="font-mono text-[var(--foreground)]">${esc(c.contenedorNum)}</strong> (${esc(c.qrId)})</div>
              <div>Naviera / Booking: <strong class="text-[var(--foreground)]">${esc(c.naviera)}</strong> · <span class="font-mono">${esc(c.booking)}</span></div>
              <div>Sello Naviero / Aduana: <strong class="font-mono text-[var(--foreground)]">${esc(c.selloNaviero)} / ${esc(c.selloAduana)}</strong></div>
            `).join('') : '<div class="text-[var(--muted-foreground)]">Sin contenedor cerrado vinculado todavía.</div>'}
            <div>Cuadre Integral Masa: <span class="badge ${r.cuadreExacto ? 'badge-success' : 'badge-error'} font-mono">${r.cuadreExacto ? 'Exacto · Δ 0.00 lb' : 'Δ ' + fmtLbs(r.deltaTotalLbs) + ' lb'}</span></div>
          </div>
        </div>

        <!-- Consolidated KPI Totals -->
        <div class="grid grid-cols-2 sm:grid-cols-4 gap-3">
          <div class="surface-subtle p-3">
            <div class="text-xs text-[var(--muted-foreground)]">Total de Cajas</div>
            <div class="text-lg font-bold tabular-nums">${fmtInt(sum.totalCajas)}</div>
          </div>
          <div class="surface-subtle p-3">
            <div class="text-xs text-[var(--muted-foreground)]">Total Libras Netas</div>
            <div class="text-lg font-bold tabular-nums">${fmtLbs(sum.totalLibrasNetas)} <span class="text-xs font-normal">lb</span></div>
          </div>
          <div class="surface-subtle p-3">
            <div class="text-xs text-[var(--muted-foreground)]">Rendimiento Final</div>
            <div class="text-lg font-bold tabular-nums" style="color:var(--success);">${fmtPct(sum.rendimientoFinalPct)}</div>
          </div>
          <div class="surface-subtle p-3">
            <div class="text-xs text-[var(--muted-foreground)]">Total FOB a Facturar</div>
            <div class="text-lg font-bold tabular-nums" style="color:var(--primary);">${fmtUsd(sum.totalFobUsd)}</div>
          </div>
        </div>

        <!-- Products by Accounting Code / Size -->
        <div class="space-y-2">
          <h3 class="text-xs font-bold uppercase tracking-wide text-[var(--muted-foreground)]">Detalle de Productos por Código Contable y Talla</h3>
          <div class="overflow-x-auto">
            <table class="data-table">
              <thead>
                <tr><th>Cód. Contable</th><th>Cuenta Ingreso</th><th>Producto / Talla</th><th>Cajas</th><th>Libras Netas</th><th>FOB Unit.</th><th>Subtotal USD</th></tr>
              </thead>
              <tbody>
                ${sum.lineItems.map(item => `
                  <tr>
                    <td class="font-mono text-xs font-bold">${esc(item.codigoContable)}</td>
                    <td class="text-xs text-[var(--muted-foreground)]">${esc(item.cuentaContable)}</td>
                    <td class="text-xs"><strong>${esc(item.descripcion)}</strong><div class="font-mono text-[var(--muted-foreground)]">Talla ${esc(item.talla)} · QR: ${esc(item.qrIds.join(', '))}</div></td>
                    <td class="tabular-nums text-xs font-semibold">${fmtInt(item.totalCajas)}</td>
                    <td class="tabular-nums text-xs font-semibold">${fmtLbs(item.librasNetas)} lb</td>
                    <td class="tabular-nums text-xs">${fmtUsd(item.precioFobUnitUsd)}</td>
                    <td class="tabular-nums text-xs font-bold">${fmtUsd(item.subtotalFobUsd)}</td>
                  </tr>
                `).join('')}
              </tbody>
            </table>
          </div>
        </div>

        <!-- Complete Chain of Origin Lots / Ponds / Guides Backed by QRs -->
        <div class="space-y-2">
          <h3 class="text-xs font-bold uppercase tracking-wide text-[var(--muted-foreground)]">Cadena Completa de Lotes / Piscinas / Guías Respaldadas por QR (${sum.originChain.length})</h3>
          <div class="overflow-x-auto">
            <table class="data-table">
              <thead>
                <tr><th>Lote</th><th>Granja / Piscina</th><th>N.º Guía</th><th>Certificación</th><th>Recibidas</th><th>Respaldo QR</th></tr>
              </thead>
              <tbody>
                ${sum.originChain.map(o => `
                  <tr>
                    <td class="font-mono text-xs font-bold">${esc(o.lotId)}</td>
                    <td class="text-xs"><strong>${esc(o.granja)}</strong><div class="text-[var(--muted-foreground)]">Piscina ${esc(o.piscina)} · ${esc(o.sector)}</div></td>
                    <td class="font-mono text-xs">${esc(o.guiaFicha)}</td>
                    <td class="text-xs"><span class="badge ${o.certValid ? 'badge-success' : 'badge-error'}">${esc(o.certificacion)}</span></td>
                    <td class="tabular-nums text-xs">${fmtLbs(o.librasRecibidas)} lb</td>
                    <td class="font-mono text-xs text-[var(--muted-foreground)]">${o.binIds.length} bines · ${esc(o.cajetaIds.join(', ') || '—')}</td>
                  </tr>
                `).join('')}
              </tbody>
            </table>
          </div>
        </div>
      `;

      actions.innerHTML = `
        <div class="flex flex-wrap items-center gap-2">
          <button type="button" class="btn-secondary text-xs" onclick="UI.downloadAcosuxImport('${esc(op.id)}','csv')">Descargar Importación Acosux (.CSV)</button>
          <button type="button" class="btn-secondary text-xs" onclick="UI.downloadAcosuxImport('${esc(op.id)}','xlsx')">Descargar Importación Acosux (.XLSX)</button>
        </div>
        <div class="flex flex-wrap items-center gap-2">
          <button type="button" class="btn-secondary text-xs" onclick="UI.closeAcosuxModal()">Cerrar</button>
          ${isSent
            ? `<span class="badge badge-success py-1.5 px-3">Enviado a Acosux · ${esc(op.acosuxComprobante)}</span>`
            : `<button type="button" class="btn-primary text-xs" ${!canSend ? 'disabled' : ''} onclick="UI.confirmSendToAcosux('${esc(op.id)}')">Confirmar Envío a Acosux</button>`
          }
        </div>
      `;
    },

    async confirmSendToAcosux(opId) {
      const res = await Engine.confirmSendOPToAcosux(opId);
      if (!res.ok) {
        playBeep(false);
        return this.toast(res.error, 'error');
      }
      playBeep(true);
      this.toast(`OP ${opId} enviada a Acosux (${res.comprobante}) — Estado: "Enviado a Acosux - Listo para Facturar".`, 'success');
      this.render();
    },

    downloadAcosuxImport(opId, format = 'xlsx') {
      const data = Engine.buildAcosuxExportData(opId);
      if (!data) return this.toast('No se encontraron datos exportables para la OP.', 'error');
      const safeOp = String(opId).replace(/[^A-Z0-9_-]/gi, '');
      if (format === 'csv') {
        const csv = ExportUtils.createCsvString(data.csvRows);
        const blob = new Blob([csv], { type: 'text/csv;charset=utf-8;' });
        ExportUtils.triggerDownload(blob, `Acosux_Importacion_${safeOp}_${todayISO()}.csv`);
        this.toast(`Archivo de importación Acosux (.CSV) generado para ${opId}.`, 'success');
      } else {
        const bytes = ExportUtils.createXlsxBytes(data.xlsxSheets);
        const blob = new Blob([bytes], { type: 'application/vnd.openxmlformats-officedocument.spreadsheetml.sheet' });
        ExportUtils.triggerDownload(blob, `Acosux_Importacion_${safeOp}_${todayISO()}.xlsx`);
        this.toast(`Libro contable Acosux (.XLSX con 3 hojas) descargado para ${opId}.`, 'success');
      }
    },

    selectAcosuxPreview(id) { this.acosuxPreviewId = id; this.render(); },
    async syncOneAcosux(id) {
      const res = await Engine.syncAcosuxVoucher(id);
      if (!res.ok) return this.toast(res.error, 'error');
      this.toast(`Comprobante ${res.doc.comprobanteAcosux} contabilizado en Acosux ERP.`, 'success');
      this.render();
    },
    async syncAllAcosux() {
      const { synced, blocked } = await Engine.syncAllPendingAcosux();
      this.toast(`Transmisión Acosux completada: ${synced} contabilizados${blocked ? `, ${blocked} bloqueados` : ''}.`, blocked ? 'warning' : 'success');
      this.render();
    },
    exportAcosuxJSON() {
      const blob = new Blob([JSON.stringify({ sistema: 'ShrimpTrace ERP/MES', empresa: state.meta.empresa, comprobantes: state.acosuxQueue }, null, 2)], { type: 'application/json' });
      const url = URL.createObjectURL(blob);
      const a = document.createElement('a'); a.href = url; a.download = `Acosux_Lote_${todayISO()}.json`; a.click();
      setTimeout(() => URL.revokeObjectURL(url), 1000);
      this.toast('Lote contable Acosux exportado en JSON.', 'success');
    },
    setAuditFilter(lvl) { this.auditFilter = lvl; this.render(); },
    runChainVerification() {
      const r = Engine.verifyAuditChain();
      if (r.ok) this.toast(`Auditoría verificada: ${r.validCount}/${r.total} hashes encadenados íntegros.`, 'success');
      else this.toast(`Ruptura de cadena detectada en secuencia #${r.brokenAt}.`, 'error');
    },
    exportFullBackup() {
      const blob = new Blob([JSON.stringify(state, null, 2)], { type: 'application/json' });
      const url = URL.createObjectURL(blob);
      const a = document.createElement('a'); a.href = url; a.download = `ShrimpTrace_Respaldo_${todayISO()}.json`; a.click();
      setTimeout(() => URL.revokeObjectURL(url), 1000);
      this.toast('Respaldo completo descargado.', 'success');
    },
    importFullBackup(e) {
      const file = e.target.files?.[0];
      if (!file) return;
      const reader = new FileReader();
      reader.onload = async () => {
        try {
          const parsed = JSON.parse(reader.result);
          if (!parsed || !parsed.passports || !Array.isArray(parsed.receptionLots)) return this.toast('Archivo de respaldo inválido.', 'error');
          state = parsed;
          await StorageEngine.save(state);
          this.toast('Respaldo restaurado y persistido correctamente.', 'success');
          this.render();
        } catch (_) { this.toast('Error al leer el archivo JSON.', 'error'); }
      };
      reader.readAsText(file);
    },
    async loadFullOperationPreset() {
      state = buildInitialState();
      await StorageEngine.save(state);
      this.terminalSelectedQr = 'CAJ-26201-03';
      this.dispatchTargetOpId = 'OP-2026-201';
      this.dispatchActiveContainerQr = null;
      this.acosuxReconcileOpId = 'OP-2026-201';
      this.acosuxAuditQr = 'CAJ-26201-03';
      this.acosuxAuditSearch = '';
      this.acosuxPreviewId = state.acosuxQueue[0]?.id || null;
      this.closePassportDrawer();
      this.closeThermalModal();
      this.closeAcosuxModal();
      this.toast('Datos de Operación cargados: OP-2026-201 (50,000 lbs · 5 lotes escalonados) y OP-2026-202 (Embarcada lista para Acosux).', 'success');
      this.render();
    },
    async resetPlantData() {
      await this.loadFullOperationPreset();
    }
  };

  window.UI = UI;
  window.ShrimpTraceEngine = Engine;
  window.ShrimpTraceQR = QRGen;
  window.ShrimpTraceExport = ExportUtils;

  function updateClock() {
    const el = document.getElementById('plant-clock');
    if (!el) return;
    const now = new Date();
    try {
      el.textContent = now.toLocaleString('es-EC', {
        timeZone: 'America/Guayaquil', day: '2-digit', month: '2-digit', year: 'numeric',
        hour: '2-digit', minute: '2-digit', second: '2-digit', hour12: false
      }) + ' ECT';
    } catch (_) { el.textContent = now.toLocaleTimeString('es-EC', { hour12: false }); }
  }

  async function init() {
    const saved = await StorageEngine.load();
    state = saved || buildInitialState();
    if (!saved) await StorageEngine.save(state);
    else StorageEngine.updatePersistenceIndicator();
    updateClock();
    setInterval(updateClock, 1000);
    UI.render();
  }

  init();
})();
