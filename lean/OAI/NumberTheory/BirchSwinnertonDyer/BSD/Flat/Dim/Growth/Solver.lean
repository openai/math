module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.L.Logs

/-!
Meta solver core for `grow`.

We keep
* direct value estimates by linear forms;
* log estimates by linear forms, the basis functions in this case being
  from **earlier** in the computation.
Thus to prove a linear form is eventually positive, we can try to find
a positive term dominating all terms of negative (or unknown) sign, using
our log estimates. This calls recursively into comparisons on earlier
forms.
-/

public meta section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth

open Lean

def Scalar.nat (c : Nat) : Scalar :=
  let x := mkRawNatLit c
  ⟨SortTag.nat.cast x, .cn c, call ``P.ofNat #[x]⟩

def Scalar.inv (s : Scalar) : ScalarM Scalar := do
  let (q,k) ← polyInv s.p
  return ⟨call ``P.invQ #[s.raw], q,
          call ``P.normInv #[s.raw,s.p.e,q.e,s.eq,k]⟩

instance (n : Nat) : OfNat Lin n where ofNat := .con (.nat n)

def arg : Expr := .bvar 0
def close (e : Expr) := mkLambda `n .default (mkConst ``Nat) e

structure Bound where
  lin : Lin
  pf : Expr
  deriving Inhabited

def Bound.x (b : Bound) := b.lin.raw

structure Logs where
  top : Option Bound := none
  bot : Option Bound := none
  deriving Inhabited

structure Node extends Logs where
  /-- Function (nat to nat). -/
  f : Expr
  up : Bound
  low : Bound
  dyad : Option Expr := none
  deriving Inhabited

structure State where
  bases : Array Logs := #[]
  cache : Std.HashMap Expr Node := {}
  exactLogs : Std.HashMap LC Node := {}
  bigCache : Std.HashMap LC (Option Expr) := {}
  littleCache : Std.HashMap (Nat × Nat) (Option Expr) := {}
  signCache : Std.HashMap (LC × Bool) (Option Expr) := {}

abbrev GrowM := StateRefT State ScalarM

def Basis.logs (a : Basis) : GrowM Logs := do
  return (← get).bases[a.idx]!

mutual

partial def basisBig? (a : Basis) : GrowM (Option Expr) := do
  if a.idx == 0 then return some (mkConst ``L.bigLn)
  let some x := (← a.logs).bot | return none
  let some p ← big? x.lin | return none
  return some (call ``L.big_log #[a.f, x.x, x.pf, p])

partial def little? (a b : Basis) : GrowM (Option Expr) := do
  -- No attempts at proving o(log n) here.
  if a.idx == b.idx || b.idx == 0 then return none
  let k := (a.idx,b.idx)
  if let some r := (← get).littleCache[k]? then return r
  let r ← go
  modify fun s => {s with littleCache := s.littleCache.insert k r}
  return r
where
  go : GrowM (Option Expr) := do
    let some y := (← b.logs).bot | return none
    if a.idx == 0 then
      let some p ← big? y.lin | return none
      return some (call ``L.littleLn #[b.f,y.x,y.pf,p])
    let some x := (← a.logs).top | return none
    let some p ← big? (y.lin - x.lin) | return none
    return some (call ``L.little_log #[a.f,b.f,x.x,y.x,x.pf,y.pf,p])

/-- Try single-hero certificate for a linear form, in its normal form. -/
partial def hero? (a : Basis) (hb : Expr) (great : Bool) (x : LC) :
    GrowM (Option Expr) := do
  match x with
  | .cn c =>
    if great then return none
    return some (call ``L.hero_con #[a.f,c.e,hb])
  | .tm c b t _ =>
    if a == b then
      let some h ← sign? c true | return none
      let some k ← hero? a hb false t | return none
      return some (call ``L.hero_step #[a.f,c.e,t.e,h,k])
    if let some h ← sign? c false then
      let some k ← hero? a hb great t | return none
      let n := if great then ``L.great_nn else ``L.mild_nn
      return some (call n #[a.f,c.e,b.f,t.e,h,k])
    let some h ← little? b a | return none
    let some k ← hero? a hb great t | return none
    let n := if great then ``L.great_little else ``L.mild_little
    return some (call n #[a.f,c.e,b.f,t.e,h,k])

partial def bigCore? (x : LC) : GrowM (Option Expr) := do
  if let some r := (← get).bigCache[x]? then return r
  let r ← Core.withIncRecDepth do
    Core.checkSystem "grow.big"
    -- pre-fill none for robustness
    modify fun s => {s with bigCache := s.bigCache.insert x none}
    for (c,a) in x.terms do
      if (← sign? c true).isNone then continue
      let some h ← basisBig? a | continue
      let some k ← hero? a h true x | continue
      return some (call ``L.hero_done #[a.f,x.e,h,k])
    return none
  modify fun s => {s with bigCache := s.bigCache.insert x r}
  return r

partial def big? (x : Lin) : GrowM (Option Expr) := do
  let some h ← bigCore? x.p | return none
  return some (call ``L.big_norm #[x.raw,x.p.e,x.eq,h])

end

def plainSign? (strict : Bool) (x : LC) : GrowM (Option Expr) := do
  match x with
  | .cn c =>
    let some p ← sign? c strict | return none
    return some (call (if strict then ``L.pos_con else ``L.nn_con) #[c.e,p])
  | .tm c a t _ =>
    let some p ← sign? c false | return none
    let some k ← plainSign? strict t | return none
    return some (call (if strict then ``L.pos_term else ``L.nn_term) #[c.e,a.f,t.e,p,k])

def linSignCore? (x : LC) (strict : Bool) : GrowM (Option Expr) := do
  let k := (x,strict)
  if let some r := (← get).signCache[k]? then return r
  let r ← (do
    if let some h ← plainSign? strict x then return some h
    let some h ← bigCore? x | return none
    let p := call ``L.big_pos #[x.e,h]
    return some (if strict then p else call ``L.pos_nn #[x.e,p]))
  modify fun s => {s with signCache := s.signCache.insert k r}
  return r

def linSign? (x : Lin) (strict : Bool) : GrowM (Option Expr) := do
  let some h ← linSignCore? x.p strict | return none
  let n := if strict then ``L.pos_norm else ``L.nn_norm
  return some (call n #[x.raw,x.p.e,x.eq,h])

def linRefl (x : Lin) := call ``L.le_refl_lin #[x.raw]

def linCmp? (x y : Lin) (strict := false) : GrowM (Option Expr) := do
  if x.raw == y.raw then
    return if strict then none else some (linRefl x)
  linSign? (y - x) strict

def major? (x y : Lin) : GrowM (Option (Lin × Expr × Expr)) := do
  if let some p ← linCmp? x y then return some (y,p,linRefl y)
  if let some p ← linCmp? y x then return some (x,linRefl x,p)
  let z := (← x.p.joint y.p).asLin
  let some p ← linCmp? x z | return none
  let some q ← linCmp? y z | return none
  return some (z,p,q)

/-- Literals. Top log rounded up; bot down; log of 0 has no lower. -/
def literal (c : Nat) : Node := Id.run do
  let x := mkRawNatLit c
  let v := Lin.con (.nat c)
  let lo := c.log2
  let dyad := c == Nat.pow 2 lo
  let hi := if c == 0 || dyad then lo else lo + 1
  let top : Bound := ⟨.con (.nat hi), call ``L.top_num #[x,mkRawNatLit hi,boolProof]⟩
  let bot := if c == 0 then none else
             some (⟨.con (.nat lo), call ``L.bot_num #[x,mkRawNatLit lo,boolProof]⟩ : Bound)
  return {
    f := close x, top := some top, bot
    up := ⟨v,call ``L.upper_con #[x]⟩
    low := ⟨v,call ``L.lower_con #[x]⟩
    dyad := if dyad then some (call ``L.dyad_num #[x,mkRawNatLit lo,boolProof]) else none
  }

def cmpVal? (f g : Node) (strict := false) : GrowM (Option Expr) := do
  let some p ← linCmp? f.up.lin g.low.lin strict | return none
  let n := if strict then ``L.strict_val else ``L.less_val
  return some (call n #[f.f,g.f,f.up.x,g.low.x,f.up.pf,g.low.pf,p])

def cmpLogs? (f g : Expr) (t b : Bound) (strict := false) : GrowM (Option Expr) := do
  let some p ← linCmp? t.lin b.lin strict | return none
  let n := if strict then ``L.strict_log else ``L.less_log
  return some (call n #[f,g,t.x,b.x,t.pf,b.pf,p])

def cmp? (f g : Node) (strict := false) : GrowM (Option Expr) := do
  if strict && f.f == close (mkRawNatLit 0) then
    if let some b := g.bot then return some (call ``L.strict_zero #[g.f,b.x,b.pf])
  if (f.up.x == g.low.x || f.up.lin.p == g.low.lin.p) && !strict then
    return ← cmpVal? f g strict
  -- prefer logs: comparison on logs often simpler
  if let (some t, some b) := (f.top,g.bot) then
    if let some p ← cmpLogs? f.f g.f t b strict then return some p
  cmpVal? f g strict

def dvdProof (f g : Node) (hf hg le : Expr) :=
  call ``L.dvd_dyad #[f.f,g.f,hf,hg,le]

/-- Key by exact log. -/
def Logs.exact? (u : Logs) : Option (LC × Bound × Bound) := do
  let t ← u.top
  let b ← u.bot
  guard (t.lin.p == b.lin.p)
  return (t.lin.p,t,b)

def withAtom (f : Expr) (logs : Logs) (dyad := (none : Option Expr)) : GrowM Node := do
  -- Optionally reuse earlier value via equality of exact logs.
  if let some (key,t,b) := logs.exact? then
    if let some g := (← get).exactLogs[key]? then
      if let some (_,t',b') := g.toLogs.exact? then
        if let some p ← cmpLogs? f g.f t b' then
          if let some q ← cmpLogs? g.f f t' b then
            return {
              f, toLogs := logs, dyad
              up := ⟨g.up.lin, call ``L.upper_pass #[f,g.f,g.up.x,p,g.up.pf]⟩
              low := ⟨g.low.lin, call ``L.lower_pass #[f,g.f,g.low.x,q,g.low.pf]⟩
            }
  let v := (Basis.mk (← get).bases.size f).val
  let node : Node := {
    f, toLogs := logs, dyad
    up := ⟨v,call ``L.upper_val #[f]⟩
    low := ⟨v,call ``L.lower_val #[f]⟩
  }
  modify fun s => {s with bases := s.bases.push logs}
  if let some (key,_,_) := logs.exact? then
    modify fun s => {s with exactLogs := s.exactLogs.insert key node}
  return node

def topViaSelf (f : Expr) (up : Bound) : Bound :=
  ⟨up.lin,call ``L.top_self #[f,up.x,up.pf]⟩

def botViaZero? (f : Expr) (low : Bound) : GrowM (Option Bound) := do
  let z := literal 0
  let some q ← linCmp? z.up.lin low.lin true | return none
  let p := call ``L.strict_val #[z.f,f,z.up.x,low.x,z.up.pf,low.pf,q]
  return some ⟨0,call ``L.bot_zero #[f,p]⟩

/-- Derive log bounds from value estimates by finding a dominant term. -/
def viaLinear (f : Expr) (up low : Bound) : GrowM Logs := do
  return ⟨some (← top), ← bot⟩
where
  top := do
    for (c,a) in up.lin.p.terms do
      if (← sign? c.neg.1 false).isSome then continue
      let some z := (← a.logs).top | continue
      let d := ((← polyMax c 0).add 1).1
      let some p ← sign? d false | continue
      let r := Scalar.ofPoly d
      if let some q ← linCmp? up.lin (a.val.scl r) then
        return ⟨z.lin + .con r,
          call ``L.top_linear #[f,up.x,a.f,z.x,d.e,up.pf,z.pf,q,p]⟩
    return topViaSelf f up
  bot := do
    for (c,a) in low.lin.p.terms do
      let some z := (← a.logs).bot | continue
      let d := (c.scale (1/2)).1
      let some p ← sign? d true | continue
      let r := Scalar.ofPoly d
      if let some q ← linCmp? (a.val.scl r) low.lin then
        return some ⟨z.lin - .con (← r.inv),
          call ``L.bot_linear #[f,low.x,a.f,z.x,d.e,low.pf,z.pf,q,p]⟩
    botViaZero? f low

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth
