module

public import OAI.Analysis.Langlands.Growth.World.TropicalRules
public import OAI.Analysis.Langlands.Growth.Compile

/-!
# Tropical tactic: rules and indices

Intern signs and their prices separately, with **no** direct LP
relationship between them (even if the input expressions mention a log!).
The first n atoms are for the price LP; the next ones are for sign
propagation and branching on sums (`vote`).
-/

namespace OAI.Analysis.Langlands.Growth.Tropical

meta section

open Lean

structure Collect where
  signs : Array Expr := #[]
  ids : Std.HashMap Expr Nat := {}
  facts : Array Fact := #[]
  cache : Number.Cache := {}

abbrev M := StateT Collect CoreM

variable (k : Kit)

def add (f : Fact) : M Unit :=
  modify fun s => { s with facts := s.facts.push f }

def rule (r : Name) (args : Array Expr) : M Unit :=
  add (k.app r args)

def need (x : Expr) : M Unit := do
  if !(← get).ids.contains x then
    if (← get).signs.size ≥ 512 then throwError "too many sign nodes"
    modify fun s => { s with ids := s.ids.insert x s.signs.size, signs := s.signs.push x }

def inputFact (f : Fact) : M Unit := do
  let t ← Compile.typeOf f
  let neg := t.isAppOf ``Not
  let t := if neg then t.appArg! else t
  let lt := t.isAppOf ``LT.lt
  let eq := t.isAppOf ``Eq
  unless lt || eq || t.isAppOf ``LE.le do return
  let x := t.appFn!.appArg!
  let y := t.appArg!
  need x; need y

  let push (b : Bool) (a c g : Expr) :=
    rule k (if b then ``World.priceLT else ``World.priceLE) #[a, c, g]
  let bridge r := k.app r #[x, y, f]
  if neg then
    if eq then
      if x == k.zero then rule k ``World.priceNeZero' #[y, f]
      if y == k.zero then rule k ``World.priceNeZero #[x, f]
    else push (!lt) y x (bridge (if lt then ``World.priceOfNotLT else ``World.priceOfNotLE))
  else if eq then
    push false x y (bridge ``World.priceLEEq)
    push false y x (bridge ``World.priceGEEq)
  else push lt x y f

def number? (x : Expr) : M (Option Number) :=
  modifyGet fun s =>
    let (r, c) := (Number.eval? k x).run s.cache
    (r, { s with cache := c })

def numeric (x : Expr) (q : Number) : M Unit := do
  let h := q.signRule k x
  if q.n == 0 then
    rule k ``World.priceZero #[x, h]
    return
  add h
  if q.n < 0 then return
  -- log bracket. Keep dyadic exponents below Lean's defeq cutoff.
  let n := q.n.natAbs
  let (hi, lo) := (max n q.d, min n q.d)
  let d := min 16 (max 1 (1023 / (hi.log2 + 1)))
  let a := ((hi ^ d) / (lo ^ d)).log2
  let b := if hi ^ d == (lo ^ d) <<< a then a else a + 1
  let r := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  rule k (if hi == n then ``World.logBracket else ``World.logBracketSmall)
    #[x, q.num, q.den, mkRawNatLit d, mkRawNatLit a, mkRawNatLit b, q.pf, r, r, r]

def visit (z : Expr) : M Unit := do
  if let some q ← number? k z then numeric k z q
  let un r := do
    need z.appArg!
    rule k r #[z.appArg!]
  let bi r fork := do
    let x := z.appFn!.appArg!
    let y := z.appArg!
    need x; need y
    if fork then need (k.app ``World.vote #[x, y])
    rule k r #[x, y]
  match z.getAppFn.constName! with
  | ``World.exp => rule k ``World.priceExp #[z.appArg!]
  | ``World.mag => un ``World.priceMag
  | ``World.sqrt => un ``World.priceSqrt
  | ``World.inv => un ``World.priceInv
  | ``World.div => bi ``World.priceDiv false
  | ``World.mul => bi ``World.priceMul false
  | ``World.add => bi ``World.priceAdd true
  | ``World.mx => bi ``World.priceMx true
  | ``World.rpow =>
    let y := z.appArg!
    let x := z.appFn!.appArg!
    need x
    rule k ``World.pricePow #[x, y]
    if let some q ← number? k y then
      if q.n == 0 then rule k ``World.pricePowZero #[x, y, q.eqz k y]
      else
        rule k ``World.pricePowNZ #[x, y, q.eqz k y]
        rule k (if q.n < 0 then ``World.pricePowNeg else ``World.pricePowPos)
          #[x, y, mkRawNatLit q.n.natAbs, q.den, q.pf]
  | _ => pure ()

def collect (i : Input) : CoreM Collect := do
  let k := i.toKit
  let go : M Unit := do
    rule k ``World.priceLn #[]
    for f in i.facts do inputFact k f
    let mut j := 0
    while j < (← get).signs.size do
      Core.checkSystem "tropical.collect"
      let x := (← get).signs[j]!
      visit k x
      for f in i.hints.getD x #[] do
        if (← Compile.typeOf f).isAppOf ``LE.le then add f
      j := j + 1
  return (← go.run {}).2

variable (c : Collect)

def Collect.n (c : Collect) := c.signs.size + 1

def raw : Problem := Id.run do
  let xs := c.signs.map fun x => k.app ``World.log #[x]
  let atoms := xs.push (k.app ``World.ln2) ++ c.signs
  return {
    k with
    atoms
    forms := (Array.range atoms.size).map (fun i => ⟨.zero, .atom i⟩)
    rules := #[]
  }

abbrev PM := StateT Problem CoreM

def zero (x : Expr) : Bool := x.isAppOf ``OfNat.ofNat

def cost (x : Expr) : Bool :=
  x.isAppOf ``World.price || x.isAppOf ``World.plus ||
    x.isAppOf ``World.scale || x.isAppOf ``World.ln2

def indexOf (x : Expr) : PM Nat := do
  let some i := c.ids[x]? | throwError "tropical sign not found"
  return i

partial def priceTerm (x : Expr) : PM Term := do
  if zero x then return .zero
  if x.isAppOf ``World.ln2 then return .atom c.signs.size
  if x.isAppOf ``World.plus then
    return .add (← priceTerm x.appFn!.appArg!) (← priceTerm x.appArg!)
  if x.isAppOf ``World.scale then
    let some n := nat? x.appFn!.appArg! | throwError "tropical scale"
    return .scale n (← priceTerm x.appArg!)
  return .atom (← indexOf c x.appArg!)

def bound (t : Expr) : PM Bound := do
  let x := t.appFn!.appArg!
  let y := t.appArg!
  let s := if t.isAppOf ``LT.lt then Strength.strict else Strength.weak
  if cost x || cost y then
    let l ← priceTerm c x
    let r ← priceTerm c y
    if let (.zero, .atom i) := (l, r) then return ⟨i, true, s⟩
    if let (.atom i, .zero) := (l, r) then return ⟨i, false, s⟩
    modifyGet fun p =>
      (⟨p.forms.size, true, s⟩, { p with forms := p.forms.push ⟨l, r⟩ })
  else if zero x then
    return ⟨c.n + (← indexOf c y), true, s⟩
  else
    return ⟨c.n + (← indexOf c x), false, s⟩

def out (r : Rule Bound) (b : Bound) : PM Unit := do
  modify fun p =>
    { p with rules := p.rules.push { r with guards := r.guards.push b.flip } }

def post (r : Rule Bound) (f : Expr → Expr) : Rule Bound :=
  { r with proof := fun args => f (r.proof args) }

partial def parse (r : Rule Bound) (t : Expr) : PM Unit := do
  if let .forallE _ h t _ := t then
    let i := r.guards.size
    let proof args := mkApp (r.proof args) args[i]!
    parse { r with proof, guards := r.guards.push (← bound c h) } t
    return
  if t.isAppOf ``And then
    parse (post r (.proj ``And 0)) t.appFn!.appArg!
    parse (post r (.proj ``And 1)) t.appArg!
    return
  let b ← bound c t
  if t.isAppOf ``Eq then
    let l := t.appFn!.appArg!
    let y := t.appArg!
    out (post r (fun h => k.app ``World.cmp_eq #[l, y, h])) b
    out (post r (fun h => k.app ``World.cmp_eq_symm #[l, y, h])) { b with lower := !b.lower }
  else out r b

public def compile (i : Input) : CoreM (Nat × Problem) := do
  let k := i.toKit
  let c ← collect i
  let go : PM Unit := c.facts.forM fun f => do
    parse k c { guards := #[], proof := fun _ => f } (← Compile.typeOf f)
  return (c.n, (← go.run (raw k c)).2)

end
end OAI.Analysis.Langlands.Growth.Tropical
