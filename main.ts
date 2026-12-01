import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';

const IN=process.env.MAKEFUN_INPUT_DIR??'/input';
const OUT=process.env.MAKEFUN_OUTPUT_DIR??'/output';

const [DIV,VAL,REF,NAM,NA,NUM,CIR]=['#DIV/0!','#VALUE!','#REF!','#NAME?','#N/A','#NUM!','#CIRC!'].map(c=>({c}));
const isE=v=>v!==null&&typeof v==='object'&&v.c!==undefined;
const fin=x=>isFinite(x)?x:NUM;
const whole=v=>isE(v)?v:Math.trunc(v);
const rk=v=>typeof v==='number'?0:typeof v==='string'?1:2;

const NT=/^\s*([+-]?(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?)\s*(%)?\s*$/;
const num=v=>typeof v==='number'?v:v===null?0:isE(v)?v:typeof v==='boolean'?+v:(m=>m?m[4]?+m[1]/100:+m[1]:VAL)(NT.exec(v));
const txt=v=>typeof v==='string'?v:v===null?'':isE(v)?v:typeof v==='boolean'?(v?'TRUE':'FALSE'):v===0?'0':''+ +v.toPrecision(15);
const boo=v=>typeof v==='boolean'?v:isE(v)?v:v===null?false:typeof v==='number'?v!==0:(u=>u==='TRUE'?true:u==='FALSE'?false:VAL)(v.toUpperCase());
const ord=(a,b)=>{if(a===null)a=[0,'',false][rk(b)];if(b===null)b=[0,'',false][rk(a)];const x=rk(a),y=rk(b);if(x!==y)return x<y?-1:1;if(x===1){a=a.toLowerCase();b=b.toLowerCase();}return a<b?-1:a>b?1:0;};

const EM=Date.UTC(1899,11,30);
const days=(y,m,d)=>Math.round((Date.UTC(y,m-1,d)-EM)/864e5);
const civil=s=>{const t=new Date(EM+s*864e5);return[t.getUTCFullYear(),t.getUTCMonth()+1,t.getUTCDate()];};

const TR=/(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Za-z]\$?[1-9]\d{0,2}(?::\$?[A-Za-z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),])/y;
function tok(s){const t=[];let i=0,m;while(i<s.length){while(i<s.length&&s[i]===' ')i++;if(i>=s.length)break;TR.lastIndex=i;if(!(m=TR.exec(s)))throw 0;i=TR.lastIndex;if(m[1]!==undefined)t.push([0,+m[1]]);else if(m[2]!==undefined)t.push([0,m[2].slice(1,-1).replaceAll('""','"')]);else if(m[3]!==undefined){const p=m[3].replaceAll('$','').split(':'),a=p[0],c=a.charCodeAt(0)-64,r=+a.slice(1);if(p.length===1)t.push([1,c,r]);else{const b=p[1],e=b.charCodeAt(0)-64,g=+b.slice(1);t.push([1,Math.min(c,e),Math.min(r,g),Math.max(c,e),Math.max(r,g)]);}}else if(m[4]!==undefined)t.push([2,m[4].toUpperCase()]);else t.push([3,m[5]]);}return t;}

function parse(src){const ts=tok(src);let p=0;const isOp=v=>{const t=ts[p];return t&&t[0]===3&&t[1]===v;};const eat=v=>isOp(v)?(p++,true):false;const prim=()=>{const t=ts[p++];if(t===undefined)throw 0;if(t[0]===0)return[0,t[1]];if(t[0]===1)return t.length===3?[1,t[1],t[2]]:[2,t[1],t[2],t[3],t[4]];if(t[0]===2){if(isOp('(')){p++;const a=[];if(!isOp(')'))do{a.push(ex(4));}while(eat(','));if(!eat(')'))throw 0;return[6,t[1],a];}if(t[1]==='TRUE'||t[1]==='FALSE')return[0,t[1]==='TRUE'];return[7,t[1]];}if(t[1]==='('){const e=ex(4);if(!eat(')'))throw 0;return e;}throw 0;};const un=()=>{if(isOp('-')){p++;return[3,'-',[0,0],un()];}if(isOp('+')){p++;return un();}return prim();};const pct=()=>{let a=un();while(isOp('%')){p++;a=[3,'/',a,[0,100]];}return a;};const LV=[['^'],['*','/'],['+','-'],['&'],['=','<>','<','>','<=','>=']];const ex=i=>{let a=i?ex(i-1):pct();while(ts[p]&&ts[p][0]===3&&LV[i].includes(ts[p][1])){const o=ts[p++][1];a=[3,o,a,i?ex(i-1):pct()];}return a;};const tree=ex(4);if(p<ts.length)throw 0;return tree;}

const constOf=s=>s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
const parseWB=text=>{const cells=[];for(const line of text.split('\n')){if(line){const[ref,content]=line.split('\t');cells.push([ref,ref.charCodeAt(0)-64,+ref.slice(1),content]);}}return cells;};
const fmt=v=>isE(v)?v.c:typeof v==='boolean'?(v?'TRUE':'FALSE'):typeof v==='string'?JSON.stringify(v):v===null?'0':''+(v===0?0:v);

function runWB(text){
const wbc=parseWB(text),at=new Map(),forms=[];
for(const[ref,c,r,content]of wbc){const f=content[0]==='=';const rec={c,r,f,ast:null,v:undefined};if(f){rec.ast=parse(content.slice(1));forms.push(rec);}else rec.v=constOf(content);at.set(r*32+c,rec);}
const refs=rec=>{const s=new Set();const w=n=>{const k=n[0];if(k===1){const g=at.get(n[2]*32+n[1]);if(g&&g.f)s.add(g);}else if(k===2){for(const g of forms)if(g.c>=n[1]&&g.c<=n[3]&&g.r>=n[2]&&g.r<=n[4])s.add(g);}else if(k===3){w(n[2]);w(n[3]);}else if(k===6)for(const a of n[2])w(a);};w(rec.ast);return s;};
const circ=new Set();
for(const rec of forms){const seen=new Set([rec]),st=[...refs(rec)];while(st.length){const x=st.pop();if(x===rec){circ.add(rec);break;}if(seen.has(x))continue;seen.add(x);st.push(...refs(x));}}
const ne=x=>num(ev(x)),wn=x=>whole(ne(x));
const val=(c,r)=>{const g=at.get(r*32+c);if(!g)return null;if(!g.f)return g.v;if(circ.has(g))return CIR;if(g.v===undefined)g.v=ev(g.ast)??0;return g.v;};
const rect=n=>n[0]===2?n.slice(1):n[0]===1?[n[1],n[2],n[1],n[2]]:null;
const cells=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(val(c,r));return o;};
const nums=a=>{const o=[];for(const n of a){const q=rect(n);if(q){for(const v of cells(q)){if(isE(v))return v;if(v===+v)o.push(v);}}else{const v=ne(n);if(isE(v))return v;o.push(v);}}return o;};
const agg=a=>{const x=nums(a);return isE(x)?x:[x,x.reduce((a,b)=>a+b,0)];};
const ex=(a,gt)=>{const x=nums(a);return isE(x)?x:x.reduce((p,v)=>gt?Math.max(p,v):Math.min(p,v),x.length?x[0]:0);};
const look=(v,l,t)=>{const y=rk(v);let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x===null||isE(x)||rk(x)!==y)continue;const o=ord(x,v);if(t===0){if(o===0)return k;}else if(t===1?o<=0:o>=0)f=k;else break;}return f;};
const part=(a,k)=>{if(a.length!==1)return VAL;const n=wn(a[0]);if(isE(n))return n;if(n<61||n>2958465)return NUM;return civil(n)[k];};
const side=(a,left)=>{if(a.length<1||a.length>2)return VAL;const t=txt(ev(a[0]));if(isE(t))return t;const n=a.length===2?wn(a[1]):1;if(isE(n))return n;if(n<0)return VAL;return left?t.slice(0,n):n===0?'':t.slice(-n);};
const rg=(a,i,l,h)=>{if(a.length<l||a.length>h)return VAL;const q=rect(a[i]);return q===null?VAL:q;};
const F={
SUM(a){const y=agg(a);return isE(y)?y:fin(y[1]);},
AVERAGE(a){const y=agg(a);if(isE(y))return y;return y[0].length?fin(y[1]/y[0].length):DIV;},
MIN(a){return ex(a,0);},
MAX(a){return ex(a,1);},
COUNT(a){let n=0;for(const x of a){const q=rect(x);if(q){for(const v of cells(q))if(v===+v)n++;}else{const v=ev(x);if(v===+v||typeof v==='boolean')n++;else if(typeof v==='string'&&!isE(num(v)))n++;}}return n;},
IF(a){if(a.length<2||a.length>3)return VAL;const c=boo(ev(a[0]));if(isE(c))return c;if(c)return ev(a[1]);return a.length===3?ev(a[2]):false;},
VLOOKUP(a){const q=rg(a,1,3,4);if(isE(q))return q;const v=ev(a[0]);if(isE(v))return v;if(v===null)return NA;const col=wn(a[2]);if(isE(col))return col;const ap=a.length===4?boo(ev(a[3])):true;if(isE(ap))return ap;if(col<1)return VAL;if(col>q[2]-q[0]+1)return REF;const k=look(v,cells([q[0],q[1],q[0],q[3]]),ap?1:0);if(k<0)return NA;return val(q[0]+col-1,q[1]+k);},
INDEX(a){const q=rg(a,0,2,3);if(isE(q))return q;let row=wn(a[1]);if(isE(row))return row;let col=1;if(a.length===3){col=wn(a[2]);if(isE(col))return col;}else if(q[1]===q[3]&&q[2]>q[0]){col=row;row=1;}if(row<1||col<1)return VAL;if(row>q[3]-q[1]+1||col>q[2]-q[0]+1)return REF;return val(q[0]+col-1,q[1]+row-1);},
MATCH(a){const q=rg(a,1,2,3);if(isE(q))return q;const v=ev(a[0]);if(isE(v))return v;if(v===null)return NA;let t=1;if(a.length===3){t=wn(a[2]);if(isE(t))return t;t=Math.sign(t);}if(q[1]!==q[3]&&q[0]!==q[2])return NA;const k=look(v,cells(q),t);return k<0?NA:k+1;},
CONCAT(a){let s='';for(const x of a){const q=rect(x);for(const v of q?cells(q):[ev(x)]){const t=txt(v);if(isE(t))return t;s+=t;}}return s;},
LEFT(a){return side(a,true);},
RIGHT(a){return side(a,false);},
LEN(a){if(a.length!==1)return VAL;const t=txt(ev(a[0]));return isE(t)?t:t.length;},
DATE(a){if(a.length!==3)return VAL;const p=[];for(const x of a){const v=wn(x);if(isE(v))return v;p.push(v);}if(p[0]<1900||p[0]>9999)return NUM;const s=days(p[0],p[1],p[2]);if(s<61||s>2958465)return NUM;return s;},
YEAR(a){return part(a,0);},
MONTH(a){return part(a,1);},
DAY(a){return part(a,2);}
};
const bi=(op,a,b)=>{if(op==='&'){const s=txt(a);if(isE(s))return s;const t=txt(b);return isE(t)?t:s+t;}if(op==='='||op==='<>'||op==='<'||op==='>'||op==='<='||op==='>='){if(isE(a))return a;if(isE(b))return b;const o=ord(a,b);return{'=':o===0,'<>':o!==0,'<':o<0,'>':o>0,'<=':o<=0,'>=':o>=0}[op];}const x=num(a);if(isE(x))return x;const y=num(b);if(isE(y))return y;const r=op==='+'?x+y:op==='-'?x-y:op==='*'?x*y:op==='/'?(y===0?DIV:x/y):null;if(r!==null)return isE(r)?r:fin(r);if(x===0)return y===0?NUM:y<0?DIV:0;const p=Math.pow(x,y);return isNaN(p)?NUM:fin(p);};
function ev(n){switch(n[0]){case 0:return n[1];case 1:return val(n[1],n[2]);case 2:return VAL;case 3:return bi(n[1],ev(n[2]),ev(n[3]));case 6:{const f=F[n[1]];return f?f(n[2]):NAM;}case 7:return NAM;}throw 0;}
return wbc.filter(x=>x[3][0]==='=').map(x=>[x[0],fmt(val(x[1],x[2]))]);
}

for(const id of readdirSync(IN)){const o=runWB(readFileSync(IN+'/'+id+'/workbook.txt','utf8'));mkdirSync(OUT+'/'+id,{recursive:true});writeFileSync(OUT+'/'+id+'/values.txt',o.map(([r,v])=>r+'\t'+v+'\n').join(''));}
