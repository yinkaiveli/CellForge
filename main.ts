import {readFileSync,writeFileSync,mkdirSync,readdirSync} from 'node:fs';
import {join} from 'node:path';
const [V,R,N,NA,NUM,D,C]='VALUE! REF! NAME? N/A NUM! DIV/0! CIRC!'.split(' ').map(x=>Symbol('#'+x));
const bad=x=>typeof x==='symbol';
const get=x=>{if(bad(x))throw x;return x};
const nr=/^\s*([+-]?(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?)\s*(%?)\s*$/i;
function num(x){
 if(typeof x!=='string')return +x;
 const m=nr.exec(x);
 if(!m)throw V;
 return +m[1]/(m[2]?100:1);
}
const str=x=>typeof x==='number'?String(+x.toPrecision(15)):typeof x==='boolean'?String(x).toUpperCase():x??'';
function bool(x){
 if(typeof x!=='string')return x!==null&&x!==0&&x!==false;
 x=x.toUpperCase();
 if(x!=='TRUE'&&x!=='FALSE')throw V;
 return x==='TRUE';
}
function fin(x){if(!Number.isFinite(x))throw NUM;return x}
const rank=x=>typeof x==='number'?0:typeof x==='string'?1:2;
function cmp(a,b){
 if(a===null&&b===null)return 0;
 const z=[0,'',false];
 a??=z[rank(b)];b??=z[rank(a)];
 const d=rank(a)-rank(b);
 if(d)return d;
 if(typeof a==='string'){a=a.toLowerCase();b=b.toLowerCase()}
 return (a>b)-(a<b);
}
const addr=s=>s.charCodeAt(0)-65+32*+s.slice(1);
const lex=/\s*("(?:[^"]|"")*"|\d+(?:\.\d+)?|\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?(?![\w.(])|[a-zA-Z_][\w.]*|<>|<=|>=|[-+*/^&=<>%(),])/gy;
const prec={ '=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'&':2,'+':3,'-':3,'*':4,'/':4,'^':5,'%':6 };
const ref=x=>x?.[0]===':'&&Array.isArray(x);
function parse(s,refs){
 const ts=Array.from(s.matchAll(lex),m=>m[1]);
 let i=0;
 function expr(p=1){
  const t=ts[i++];
  let x;
  if(t==='('){x=expr();i++}
  else if(t==='+'||t==='-')x=[t,expr(7)];
  else if(t[0]==='"')x=t.slice(1,-1).replaceAll('""','"');
  else if(/^\d/.test(t))x=+t;
  else if(ts[i]==='('){
   const args=[];
   if(ts[++i]!==')'){do args.push(expr());while(ts[i++]===',')}
   else i++;
   x=['f',t.toUpperCase(),args];
  }else if(/^\$?[A-Z]\$?[1-9]\d{0,2}(?::|$)/.test(t)){
   const [a,b=a]=t.replaceAll('$','').split(':').map(addr);
   x=[':',Math.min(a%32,b%32),Math.min(a>>5,b>>5),Math.max(a%32,b%32),Math.max(a>>5,b>>5),t.includes(':')];
   refs.push(x);
  }else{
   const u=t.toUpperCase();
   x=u==='TRUE'?true:u==='FALSE'?false:N;
  }
  while(prec[ts[i]]>=p){
   const o=ts[i++];
   x=o==='%'?[o,x]:[o,x,expr(prec[o]+1)];
  }
  return x;
 }
 return expr();
}
function cycles(fs){
 const stack=[];
 let id=0;
 function visit(f){
  let low=f.index=++id;
  stack.push(f);
  for(const g of f.edges){
   if(!g.index)low=Math.min(low,visit(g));
   else if(g.index>0)low=Math.min(low,g.index);
  }
  if(low===f.index){
   const loop=stack.at(-1)!==f||f.edges.includes(f);
   let g;
   do{g=stack.pop();g.index=-1;if(loop)g.v=C}while(g!==f);
  }
  return low;
 }
 for(const f of fs)if(!f.index)visit(f);
}
const names='SUM AVERAGE MIN MAX COUNT CONCAT IF INDEX MATCH VLOOKUP LEFT RIGHT LEN DATE YEAR MONTH DAY'.split(' ');
const arity=[23,23,23,34,12,12,11,33,11,11,11];
const day=864e5;
function limit(n){if(n<61||n>2958465)throw NUM;return n}
function date(y,m,d){
 if(y<1900||y>9999)throw NUM;
 m=y*12+m-1;
 y=Math.floor(m/12);
 const k=Math.floor(y/400);
 return limit(Date.UTC(y-k*400+400,m-y*12,1)/day+(k-1)*146097+d-1+25569);
}
function sheet(s){
 const map=new Map(), fs=[];
 for(const line of s.split('\n')){
  if(!line)continue;
  const i=line.indexOf('\t'), r=line.slice(0,i), x=line.slice(i+1), id=addr(r);
  const f={r,id};
  if(x[0]==='='){
   f.refs=[];
   f.ast=parse(x.slice(1),f.refs);
   fs.push(f);
  }else f.v=x[0]==="'"?x.slice(1):x==='TRUE'?true:x==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(x)?+x:x;
  map.set(id,f);
 }
 for(const f of fs)f.edges=fs.filter(({id})=>f.refs.some(([,l,t,r,b])=>id%32>=l&&id%32<=r&&id>>5>=t&&id>>5<=b));
 cycles(fs);
 function value(f){
  if(!f)return null;
  if(f.v===undefined){
   try{f.v=ev(f.ast)??0}catch(e){if(!bad(e))throw e;f.v=e}
  }
  return f.v;
 }
 const at=(c,r)=>value(map.get(c+32*r));
 function* range([,l,t,r,b],down=false){
  for(let y=t;y<=b;y++)for(let x=l;x<=(down?l:r);x++)yield at(x,y);
 }
 function safe(a){try{return ev(a)}catch(e){if(!bad(e))throw e;return e}}
 function agg(k,args){
  let n=0,sum=0,edge,out='';
  for(const a of args){
   const r=ref(a);
   for(let x of r?range(a):[k===4?safe(a):ev(a)]){
    if(k===4){
     if(typeof x==='number'||!r&&(typeof x==='boolean'||typeof x==='string'&&nr.test(x)))n++;
    }else if(k===5)out+=str(get(x));
    else if(typeof get(x)==='number'||!r){
     x=num(x);sum+=x;
     if(!n++||(k===2?x<edge:x>edge))edge=x;
    }
   }
  }
  if(k===1&&!n)throw D;
  return k===0?fin(sum):k===1?fin(sum/n):k===4?n:k===5?out:edge??0;
 }
 const int=x=>Math.trunc(num(ev(x)));
 function call(name,args){
  const k=names.indexOf(name), n=args.length, [a,b,c,d]=args;
  if(k<0)throw N;
  if(k<6)return agg(k,args);
  const z=arity[k-6];
  if(n<(z/10|0)||n>z%10)throw V;
  if(k===6)return bool(ev(a))?ev(b):n===3&&ev(c);
  if(k===7){
   if(!ref(a))throw V;
   const [,l,t,r,h]=a;
   let y=int(b), x=n===3?int(c):1;
   if(n===2&&t===h&&l<r){x=y;y=1}
   if(x<1||y<1)throw V;
   if(x>r-l+1||y>h-t+1)throw R;
   return get(at(l+x-1,t+y-1));
  }
  if(k<10){
   const v=ev(a), down=k===9;
   if(v===null)throw NA;
   if(!ref(b))throw V;
   const [,l,t,r,h]=b, x=down?int(c):1;
   const mode=down?+(n===3||bool(ev(d))):n===2?1:Math.sign(int(c));
   if(x<1)throw V;
   if(x>r-l+1)throw R;
   if(!down&&l<r&&t<h)throw NA;
   let i=0, hit=0;
   for(const key of range(b,down)){
    i++;
    if(typeof key!==typeof v)continue;
    const order=cmp(key,v);
    if(mode===0){if(!order){hit=i;break}}
    else if(mode===1?order>0:order<0)break;
    else hit=i;
   }
   if(!hit)throw NA;
   return down?get(at(l+x-1,t+hit-1)):hit;
  }
  if(k<13){
   const s=str(ev(a));
   if(k===12)return s.length;
   const x=n===1?1:int(b);
   if(x<0)throw V;
   return k===10?s.slice(0,x):x===0?'':s.slice(-x);
  }
  if(k===13)return date(int(a),int(b),int(c));
  const dt=new Date((limit(Math.floor(num(ev(a))))-25569)*day);
  return k===14?dt.getUTCFullYear():k===15?dt.getUTCMonth()+1:dt.getUTCDate();
 }
 function ev(a){
  if(!Array.isArray(a))return get(a);
  const [o,x,y]=a;
  if(o===':'){if(a[5])throw V;return get(at(x,y))}
  if(o==='f')return call(x,y);
  const l=ev(x);
  if(o==='&')return str(l)+str(ev(y));
  if(o==='%')return num(l)/100;
  if(y===undefined)return o==='+'?l:-num(l);
  if(prec[o]===1){
   const d=cmp(l,ev(y));
   return o==='='?d===0:o==='<>'?d!==0:o==='<'?d<0:o==='>'?d>0:o==='<='?d<=0:d>=0;
  }
  const u=num(l),v=num(ev(y));
  if(o==='/'&&v===0)throw D;
  if(o==='^'&&u===0&&v<=0)throw v?D:NUM;
  return fin(o==='+'?u+v:o==='-'?u-v:o==='*'?u*v:o==='/'?u/v:Math.pow(u,v));
 }
 return fs.map(f=>{
  const x=value(f);
  return f.r+'\t'+(bad(x)?x.description:typeof x==='string'?JSON.stringify(x):typeof x==='boolean'?str(x):String(x))+'\n';
 }).join('');
}
const {MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env;
for(const id of readdirSync(I).sort()){
 const dir=join(O,id);
 mkdirSync(dir,{recursive:true});
 writeFileSync(join(dir,'values.txt'),sheet(readFileSync(join(I,id,'workbook.txt'),'utf8')));
}
