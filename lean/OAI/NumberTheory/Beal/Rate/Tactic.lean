/-
Compare Lean.Expr.
The truth helper parallels reflBoolTrue. See also truePf in Numerics.

Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

public import OAI.NumberTheory.Beal.Rate.Pair
public meta import OAI.NumberTheory.Beal.Rate.Pair
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# Rates tactic

For explicit quantitative estimates in the entropy calibration and synthesis.
See `rates`. Similar goal to the nat slack-bound tactic in
Transcendence.Tensor.Diagonal.Bound. Here we want to handle real expressions,
including exp/log as well as arithmetic operations. We use coarse interval
arithmetic with endpoints on an exponential ladder (`OAI.NumberTheory.Beal.Rate.Ladder`),
and forward-propagate bounds through a DAG of expressions and through
provided inequalities. Proof terms consist of interval certificates (`Fits`
lemmas).
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Rate.Ladder

meta section

open Lean Elab Tactic

private def ap (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

private def truth : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def intExpr : Int → Expr
  | .ofNat n => ap ``Int.ofNat #[mkRawNatLit n]
  | .negSucc n => ap ``Int.negSucc #[mkRawNatLit n]

private def uExpr : U → Expr
  | .pos i => ap ``U.pos #[intExpr i]
  | .neg i => ap ``U.neg #[intExpr i]
  | .zero => mkConst ``U.zero
  | .any => mkConst ``U.any

private def boxExpr (a : Box) : Expr := ap ``Box.mk #[uExpr a.l, uExpr a.u]

/-- Head beta/zeta reduction only. No delta or instance matching. -/
private def head (Γ : LocalContext) : Nat → Expr → Expr
  | 0, e => e.consumeMData
  | k+1, e =>
    let e := e.consumeMData
    if e.isHeadBetaTarget then head Γ k e.headBeta else
    match e.getAppFn with
    | .mdata _ f => head Γ k (mkAppN f e.getAppArgs)
    | .letE _ _ x b _ => head Γ k (mkAppN (b.instantiate1 x) e.getAppArgs)
    | .fvar i =>
      match (Γ.find? i).bind fun d => d.value? with
      | some f => head Γ k (mkAppN f e.getAppArgs)
      | none => e
    | _ => e

private def wh (Γ : LocalContext) := head Γ 16

/-- A proof of a box enclosure. -/
private structure Cert where
  b : Box
  pr : Expr
  deriving Inhabited

private def Cert.be (a : Cert) := boxExpr a.b

private inductive Ty
  | nat
  | real
  deriving BEq, Inhabited

private def ty? (e : Expr) : Option Ty :=
  if e.isConstOf ``Nat then some .nat
  else if e.isConstOf ``Real then some .real
  else none

private def Ty.embed : Ty → Expr → Expr
  | .nat, e => ap ``Fits.cast #[e]
  | .real, e => e

/-- Node number, expression (in its original type), and real expression
certified by the table there. -/
private structure Ref where
  idx : Nat
  x : Expr
  real : Expr
  deriving Inhabited

private abbrev Table := Array Cert

/-- A step of bound propagation. -/
private structure Rule where
  out : Ref
  eval : Table → Cert

private structure Graph where
  memo : Std.HashMap Expr Ref := {}
  xs : Array Expr := #[]  -- real expression at each id
  initial : Table := #[]
  rules : Array Rule := #[]

private abbrev Build := StateM Graph

private def node (s : Expr) (ty : Ty) (e : Expr) : Build Ref := do
  let x := ty.embed e
  let init : Cert := match ty with
    | .nat => ⟨.nn, ap ``Fits.natNN #[s, e]⟩
    | .real => ⟨.any, ap ``Fits.any #[s, x]⟩
  modifyGet fun g =>
    let r : Ref := ⟨g.xs.size, e, x⟩
    (r, {g with xs := g.xs.push x, initial := g.initial.push init, memo := g.memo.insert e r})

private def addRule (r : Ref) (f : Table → Cert) : Build Unit :=
  modify fun g => { g with rules := g.rules.push ⟨r, f⟩ }

private def propagateLe (s : Expr) (x y : Ref) (h : Expr) : Build Unit := do
  unless x.idx == y.idx do
    addRule x fun t =>
      let a := t[y.idx]!
      ⟨a.b.below, ap ``Fits.below #[s, x.real, y.real, a.be, a.pr, h]⟩
    addRule y fun t =>
      let a := t[x.idx]!
      ⟨a.b.above, ap ``Fits.above #[s, x.real, y.real, a.be, a.pr, h]⟩

private structure Unary where
  op : Box → Box
  lemmaName : Name
  back? : Option ((Box → Box) × Name) := none

private structure Binary where
  op : Box → Box → Box
  lemmaName : Name

private def Unary.insert (s : Expr) (u : Unary) (r x : Ref) : Build Unit := do
  addRule r fun t =>
    let a := t[x.idx]!
    ⟨u.op a.b, ap u.lemmaName #[s, x.x, a.be, a.pr]⟩
  if let some (op, n) := u.back? then
    addRule x fun t =>
      let a := t[r.idx]!
      ⟨op a.b, ap n #[s, x.x, a.be, a.pr]⟩

private def Binary.insert (s : Expr) (u : Binary) (r x y : Ref) : Build Unit :=
  addRule r fun t =>
    let a := t[x.idx]!
    let b := t[y.idx]!
    ⟨u.op a.b b.b, ap u.lemmaName #[s, x.x, y.x, a.be, b.be, a.pr, b.pr]⟩

private def negU : Unary := ⟨Box.neg, ``Fits.neg, some (Box.neg, ``Fits.neg_back)⟩
private def absU : Unary :=
  ⟨Box.abs, ``Fits.abs, some (fun a => ⟨a.u, a.u⟩, ``Fits.abs_back)⟩

/-- Binary expansion of a small bit-length exponent. -/
private def powNat (s x : Expr) (a : Cert) (n : Nat) : Cert :=
  if n = 0 then
    ⟨.one, ap ``Fits.pow_zero #[s, x]⟩
  else if n = 1 then
    ⟨a.b, ap ``Fits.pow_one #[s, x, a.be, a.pr]⟩
  else if n = 2 then
    ⟨a.b.sq, ap ``Fits.sq #[s, x, a.be, a.pr]⟩
  else
    let k := n/2
    let b := powNat s x a k
    if n % 2 == 0 then
      ⟨b.b.sq, ap ``Fits.pow_double #[s, x, mkRawNatLit k, b.be, b.pr]⟩
    else
      ⟨b.b.sq.mul a.b,
        ap ``Fits.pow_odd #[s, x, mkRawNatLit k, a.be, b.be, a.pr, b.pr]⟩
termination_by n
decreasing_by omega

private def zpowConst (s x : Expr) (a : Cert) (i : Int) : Cert :=
  let k := i.natAbs
  let b := powNat s x a k
  let args := #[s, x, mkRawNatLit k, b.be, b.pr]
  if i < 0 then
    ⟨b.b.inv, ap ``Fits.zpowNeg args⟩
  else
    ⟨b.b, ap ``Fits.zpowNat args⟩

private def lit? (e : Expr) : Option Nat :=
  e.nat? <|> e.rawNatLit?

private def small (i : Int) : Bool := i.natAbs.log2 ≤ 127

private def safeInt (i : Int) : Option Int :=
  if small i then some i else none

/-- Small closed expressions for exponents; resulting integer must be
definitionally equal to the input (for standard operations on ℕ/ℤ).
Shallow, and cap the exponents in powers here at 30. -/
private def smallRaw : Nat → Bool → Expr → Option Int
  | 0, _, _ => none
  | k+1, nat, e => do
    let e := e.consumeMData
    if let some n := lit? e then
      safeInt n
    else
      match_expr (meta := false) e with
      | Int.ofNat x => smallRaw k true x
      | Nat.cast _ _ x => smallRaw k true x
      | Neg.neg _ _ x =>
        if nat then none else safeInt (-(← smallRaw k false x))
      | HAdd.hAdd _ _ _ _ x y => safeInt ((← smallRaw k nat x) + (← smallRaw k nat y))
      | HSub.hSub _ _ _ _ x y =>
        let d := (← smallRaw k nat x) - (← smallRaw k nat y)
        safeInt (if nat then max d 0 else d)
      | HMul.hMul _ _ _ _ x y => safeInt ((← smallRaw k nat x) * (← smallRaw k nat y))
      | HPow.hPow _ β _ _ x y =>
        guard (β.isConstOf ``Nat)
        let n := (← smallRaw k true y).toNat
        guard (n ≤ 30)
        safeInt ((← smallRaw k nat x) ^ n)
      | _ => none

private def small? (nat : Bool) (e : Expr) : Option Int :=
  -- Only closed exponents: avoids large open arithmetic reductions.
  if e.hasFVar || e.hasMVar || e.hasLevelParam then none else
    smallRaw 6 nat e

private structure Config where
  s : Expr
  Γ : LocalContext
  -- comparisons by context to chosen scale
  cmp : Array (Expr × Bool × Expr)

private def Config.rate (cfg : Config) (t : Expr) (i : Int) : Cert := Id.run do
  let s := cfg.s
  let k := intExpr i
  if Box.homeOK i then
    let tc := wh cfg.Γ t
    if tc == wh cfg.Γ s then
      return ⟨Box.home i, ap ``Fits.home #[s, k, truth]⟩
    for (t', smaller, h) in cfg.cmp do
      if tc == t' then
        let args := #[s, t, k, truth, h]
        return if smaller then
          ⟨Box.smaller i, ap ``Fits.smaller args⟩
        else ⟨Box.larger i, ap ``Fits.larger args⟩
  return ⟨Box.foreign i, ap ``Fits.foreign #[s, t, k]⟩

private inductive Op where
  | known (c : Cert)
  | un (u : Unary) (α : Ty) (x : Expr)
  | bi (u : Binary) (α : Ty) (x y : Expr)
  | pow (z : Bool) (x : Expr) (i : Int)
  | natCast (x : Expr)

private def powOp (z : Bool) (x k : Expr) : Option Op := do
  let i ← small? (!z) k
  guard (i.natAbs ≤ 256)
  return .pow z x i

private def natLit (s : Expr) (n : Nat) : Op :=
  .known ⟨Box.lit n, ap ``Fits.lit #[s, mkRawNatLit n]⟩

private def Config.opReal (cfg : Config) (e : Expr) : Option Op := do
  if let some n := lit? e then
    return match n with
      | 0 => .known ⟨.zero, ap ``Fits.zero #[cfg.s]⟩
      | 1 => .known ⟨.one, ap ``Fits.one #[cfg.s]⟩
      | n => natLit cfg.s n
  let bi (op : Box → Box → Box) (lem : Name) (α β x y : Expr) := do
    guard (α.isConstOf ``Real && β.isConstOf ``Real)
    return Op.bi ⟨op,lem⟩ .real x y
  match_expr (meta := false) e with
  | Rate.r t k => return .known (cfg.rate t (← small? false k))
  | Nat.cast _ _ x => return .natCast x
  | Neg.neg _ _ x => return .un negU .real x
  | HMul.hMul α β _ _ x y => bi Box.mul ``Fits.mul α β x y
  | HAdd.hAdd α β _ _ x y => bi Box.add ``Fits.add α β x y
  | HSub.hSub α β _ _ x y => bi Box.sub ``Fits.sub α β x y
  | HDiv.hDiv α β _ _ x y => bi Box.div ``Fits.div α β x y
  | Max.max _ _ x y => return .bi ⟨Box.max, ``Fits.max⟩ .real x y
  | Min.min _ _ x y => return .bi ⟨Box.min, ``Fits.min⟩ .real x y
  | Inv.inv _ _ x =>
    return .un ⟨Box.inv, ``Fits.inv, some (Box.inv, ``Fits.inv_back)⟩ .real x
  | abs _ _ _ x => return .un absU .real x
  | Norm.norm α _ x =>
    guard (α.isConstOf ``Real)
    return .un absU .real x
  | Real.exp x =>
    return .un ⟨Box.exp, ``Fits.exp, some (Box.log, ``Fits.exp_back)⟩ .real x
  | Real.log x =>
    let back (b : Box) := let u := b.exp.u; Box.mk u u
    return .un ⟨Box.log, ``Fits.log, some (back, ``Fits.log_back)⟩ .real x
  | Real.sqrt x => return .un ⟨Box.sqrt, ``Fits.sqrt, none⟩ .real x
  | HPow.hPow α β _ _ x k =>
    guard (α.isConstOf ``Real)
    guard (β.isConstOf ``Nat || β.isConstOf ``Int)
    powOp (β.isConstOf ``Int) x k
  | _ => none

private def Config.opNat (cfg : Config) (e : Expr) : Option Op := do
  if let some n := lit? e then return natLit cfg.s n
  let bi (op : Box → Box → Box) (lem : Name) (α β x y : Expr) := do
    guard (α.isConstOf ``Nat && β.isConstOf ``Nat)
    return Op.bi ⟨op,lem⟩ .nat x y
  match_expr (meta := false) e with
  | Rate.n t k =>
    let b := cfg.rate t (← small? true k)
    return .known ⟨b.b, ap ``Fits.viaN #[cfg.s, t, k, b.be, b.pr]⟩
  | Rate.base t =>
    let b := cfg.rate t 1
    return .known ⟨b.b, ap ``Fits.viaBase #[cfg.s, t, b.be, b.pr]⟩
  | Nat.zero => return natLit cfg.s 0
  | Nat.succ x =>
    return .un ⟨(fun a => a.add .one), ``Fits.natSucc, none⟩ .nat x
  | HMul.hMul α β _ _ x y => bi Box.mul ``Fits.natMul α β x y
  | HAdd.hAdd α β _ _ x y => bi Box.add ``Fits.natAdd α β x y
  | HSub.hSub α β _ _ x y => bi (fun a b => (a.sub b).max .zero) ``Fits.natSub α β x y
  | HDiv.hDiv α β _ _ x y => bi (fun a b => (a.div b).floor) ``Fits.natDiv α β x y
  | Max.max _ _ x y => return .bi ⟨Box.max, ``Fits.natMax⟩ .nat x y
  | Min.min _ _ x y => return .bi ⟨Box.min, ``Fits.natMin⟩ .nat x y
  | Nat.floor α _ _ _ x =>
    guard (α.isConstOf ``Real)
    return .un ⟨Box.floor, ``Fits.floor, none⟩ .real x
  | Nat.ceil α _ _ _ x =>
    guard (α.isConstOf ``Real)
    return .un ⟨Box.ceil, ``Fits.ceil, none⟩ .real x
  | HPow.hPow α β _ _ x k =>
    guard (α.isConstOf ``Nat && β.isConstOf ``Nat)
    powOp false x k
  | _ => none

private def Config.op (cfg : Config) : Ty → Expr → Option Op
  | .nat => cfg.opNat
  | .real => cfg.opReal

private def Config.parse (cfg : Config) : Nat → Ty → Expr → Build Ref
  | 0, ty, e => do
    if let some r ← modifyGet (fun g => (g.memo[e]?, g))   then return { r with x := e }
    node cfg.s ty e
  | k+1, ty, e0 => do
    let e := wh cfg.Γ e0
    if let some r ← modifyGet (fun g => (g.memo[e]?, g))   then return { r with x := e0 }
    let s := cfg.s
    let r ← match cfg.op ty e with
    | some (.natCast x) =>
      let rx ← cfg.parse k .nat x
      modify fun g => {g with memo := g.memo.insert e rx}
      pure rx
    | some (.known c) =>
      let r ← node s ty e
      addRule r (fun _ => c)
      pure r
    | some (.un u α x) =>
      let rx ← cfg.parse k α x
      let r ← node s ty e
      u.insert s r rx
      pure r
    | some (.bi b α x y) =>
      let rx ← cfg.parse k α x
      let ry ← cfg.parse k α y
      let r ← node s ty e
      b.insert s r rx ry
      pure r
    | some (.pow z x i) =>
      let rx ← cfg.parse k ty x
      let r ← node s ty e
      match ty with
      | .real =>
        if z then
          addRule r (fun t => zpowConst s x t[rx.idx]! i)
        else
          addRule r (fun t => powNat s x t[rx.idx]! i.toNat)
      | .nat =>
        addRule r fun t =>
          let n := i.toNat
          let p := powNat s (Ty.nat.embed x) t[rx.idx]! n
          ⟨p.b, ap ``Fits.natPow #[s, x, mkRawNatLit n, p.be, p.pr]⟩
      pure r
    | none => node s ty e
    return { r with x := e0 }

private inductive Rel
  | le | lt | eq

private structure Ineq where
  α : Expr
  rel : Rel
  x : Expr
  y : Expr

private def ineq? (e : Expr) : Option Ineq :=
  match_expr e with
  | LE.le α _ x y => some ⟨α, .le, x, y⟩
  | LT.lt α _ x y => some ⟨α, .lt, x, y⟩
  | GE.ge α _ y x => some ⟨α, .le, x, y⟩
  | GT.gt α _ y x => some ⟨α, .lt, x, y⟩
  | Eq α x y => some ⟨α, .eq, x, y⟩
  | Nat.le x y => some ⟨mkConst ``Nat, .le, x, y⟩
  | Nat.lt x y => some ⟨mkConst ``Nat, .lt, x, y⟩
  | _ => none

private structure Hint where
  c : Ineq
  pr : Expr

private def collect (Γ : LocalContext) : Nat → Expr → Expr → Array Hint → Array Hint
  | 0, _, _, hs => hs
  | k+1, e, h, hs =>
    let e := wh Γ e
    let h₁ := Expr.proj ``And 0 h
    let h₂ := Expr.proj ``And 1 h
    match_expr e with
    | And p q => collect Γ k q h₂ (collect Γ k p h₁ hs)
    | Membership.mem α _ _ domain x =>
      let add (l u : Rel) (a b : Expr) :=
        (hs.push ⟨⟨α, l, a, x⟩, h₁⟩).push ⟨⟨α, u, x, b⟩, h₂⟩
      match_expr wh Γ domain with
      | Set.Icc _ _ a b => add .le .le a b
      | Set.Ioc _ _ a b => add .lt .le a b
      | Set.Ico _ _ a b => add .le .lt a b
      | Set.Ioo _ _ a b => add .lt .lt a b
      | _ => hs
    | _ =>
      match ineq? e with
      | some c => hs.push ⟨c,h⟩
      | none => hs

private def mkConfig (Γ : LocalContext) (s : Expr) (hs : Array Hint) : Config :=
  let s' := wh Γ s
  ⟨s, Γ, hs.filterMap fun h => do
    guard (h.c.α.isConstOf ``Rate)
    let .le := h.c.rel | none
    let x := wh Γ h.c.x
    let y := wh Γ h.c.y
    if y == s' then
      some (x, true, h.pr)
    else if x == s' then
      some (y, false, h.pr)
    else
      none⟩

private def Config.hint (cfg : Config) (h : Hint) : Build Unit := do
  let some ty := ty? h.c.α | return ()
  let parse := cfg.parse 48 ty
  let x := h.c.x
  let y := h.c.y
  let rx ← parse x
  let ry ← parse y
  match h.c.rel with
  | .eq =>
    let heq := match ty with
      | .nat => ap ``Helper.nToEq #[x, y, h.pr]
      | .real => h.pr
    let args := #[rx.real, ry.real, heq]
    propagateLe cfg.s rx ry (ap ``Helper.eqToLe args)
    propagateLe cfg.s ry rx (ap ``Helper.eqToGe args)
  | .le =>
    let hle := match ty with
      | .nat => ap ``Helper.nToLe #[x, y, h.pr]
      | .real => h.pr
    propagateLe cfg.s rx ry hle
  | .lt =>
    match ty with
    | .real =>
      propagateLe cfg.s rx ry (ap ``Helper.toLe #[x, y, h.pr])
    | .nat =>
      let hle := ap ``Nat.le_of_lt #[x, y, h.pr]
      propagateLe cfg.s rx ry (ap ``Helper.nToLe #[x, y, hle])
      let sx := ap ``Nat.succ #[x]
      let rsx ← parse sx
      propagateLe cfg.s rsx ry (ap ``Helper.nToLe #[sx, y, h.pr])

private def update (s : Expr) (step : Rule) (changed : Bool) (t : Table) : Bool × Table :=
  let a := t[step.out.idx]!
  let b := step.eval t
  let i := a.b.inter b.b
  if i == a.b then
    (changed, t)
  else
    let c : Cert := if i == b.b then b else ⟨i, ap ``Fits.inter
      #[s, step.out.real, a.be, b.be, a.pr, b.pr]⟩
    (true, t.set! step.out.idx c)

private def finish (s : Expr) (ty : Ty) (rel : Rel) (x y : Ref)
    (t : Table) : Option Expr := do
  let prove (x y : Ref) (strict : Bool) : Option Expr := do
    let a := t[x.idx]!
    let b := t[y.idx]!
    guard ((if strict then Box.lt else Box.le) a.b b.b)
    some (ap (if strict then ``Fits.lt else ``Fits.le)
      #[s, x.real, y.real, a.be, b.be, a.pr, b.pr, truth])
  let pr ← match rel with
    | .le => prove x y false
    | .lt => prove x y true
    | .eq =>
      some (ap ``Helper.eqOfLe #[x.real, y.real, ← prove x y false, ← prove y x false])
  if ty == .real then
    some pr
  else
    let nm := match rel with
      | .le => ``Helper.nOfLe
      | .lt => ``Helper.nOfLt
      | .eq => ``Helper.nOfEq
    some (ap nm #[x.x, y.x, pr])

/-- Error reporting. -/
private def rungName : Nat → Int → String
  | 0, i => s!"L({i})"
  | k+1, i =>
    if cap < i then s!"exp({rungName k (i-cap)})"
    else if i < -cap then s!"exp(-{rungName k (-i-cap)})"
    else if i == 0 then "1"
    else
      let d : Int := Nat.gcd i.natAbs res.natAbs
      if d == res then s!"r({i/d})" else s!"r({i/d}/{res/d})"

private def boundName (neg : Bool) : U → String
  | .zero => "0"
  | .any => "?"
  | .pos i => (if neg then "-" else "") ++ rungName 5 i
  | .neg i => (if neg then "" else "-") ++ rungName 5 i

private def boxName (b : Box) := s!"[{boundName true b.l}, {boundName false b.u}]"

private def solve (cfg : Config) (hs : Array Hint) (ty : Ty) (goal : Ineq) (verbose : Bool) :
    Except MessageData Expr := Id.run do
  let build : Build (Ref × Ref × Nat) := do
    let x ← cfg.parse 48 ty goal.x
    let y ← cfg.parse 48 ty goal.y
    let n ← modifyGet fun g => (g.xs.size, g)
    for h in hs do cfg.hint h
    return (x,y,n)
  let ((x,y,n), g) := build.run {}
  let mut t := g.initial
  for _ in [:8] do
    let (changed, t') := g.rules.foldl (fun (changes,b) r => update cfg.s r changes b) (false,t)
    t := t'
    if let some pr := finish cfg.s ty goal.rel x y t then return .ok pr
    unless changed do break
  let mut msg := m!"Rate {cfg.s}: left {boxName t[x.idx]!.b}, right {boxName t[y.idx]!.b}"
  if verbose then
    for i in [:min 40 n] do
      msg := msg ++ m!"\n  {boxName t[i]!.b} : {g.xs[i]!}"
    if 40 < n then msg := msg ++ "\n  …"
  return .error msg

end

public syntax rate_arg := ident <|> ("(" term ")")

public meta section
open Lean Elab Tactic

syntax rate_hints := " [" term,* "]"

/--
`rates`: try proving a coarse comparison (≤, <, = over ℝ or ℕ) via
interval arithmetic in powers of a large parameter `s : Rate`.

Syntax:

* `rates`: use inequalities in context. Tries each local Rate variable
  as the scale.
* `rates [h₁, h₂]`: extra inequalities (terms without metavariables).
* `rates s`: explicit scale (identifier or parenthesized term).
* `rates only`: ignore context inequalities. Example with all options:
  `rates only (g.rate) [hbound]`.
* `rates?`: more detailed bounds in error messages.

Example: `a ≤ s.r 10`, `|b| ≤ s.r 2` imply
`a * Real.exp (-(s.r 1)) + b ≤ s.r 3`.

Arithmetic:

* Bounds on both sides by signed powers (exponent resolution 10⁻⁶).
  E.g., each small literal n ≥ 2 enclosed in [1, s^0.000001].
  Uses iterated exponentials outside the central region; so also good at
  proving bounds between well-separated exponentials.
* Supports `s.r k`, `s.n k` with closed small exponents k, literals and
  limited arithmetic on exponents (stay within ±10^13; larger ok to
  intermediate-wise ±10^30 except within `^`). Also supports `s.base`.
  If other Rates present, uses a direct hypothesis of comparison with s
  (`t ≤ s` or `s ≤ t`) to bound their powers.
* Supports numerals (integers up to 10^30), + * - /, min/max, powers
  (closed exponent up to 256; for real bases also negative integer powers),
  sqrt, abs, norm (real), exp, log (absent sign information can give poor
  bounds), inverse, nat cast, nat floor/ceil.

Propagation:

* Uses interval arithmetic FORWARD only. Also propagates inequalities:
  if `x ≤ y` use upper bound on y to improve x, lower bound on x to improve
  y. Limited backwards rules at (-x), |x|, exp, log, inverse. Several passes
  (not guaranteed to reach a fixed point). Hypotheses may include conjunctions
  and membership in Icc/Ioc/Ico/Ioo.
* No tracking strict inequalities (except converting x < y over naturals
  to x + 1 ≤ y), so to bound a reciprocal using positivity, include a
  quantitative lower bound.
* Matching is syntactic (with some head reduction of lets and lambdas).
  For example it won't always identify two occurrences of a number written
  slightly differently. For `r`/`n` and power exponents particularly,
  must use closed expressions like `(-2 * 10 ^ 9)`, not lets, notation
  parameters not specialized, etc. Bounds are conservative and propagate
  through compound expressions independently: no cancellation.

Intended for ordinary real/natural expressions only (including ordinary
instances, no type aliases). Nonstandard instances that make arithmetic
or notation mean something else can lead to kernel rejection. As elsewhere,
take care not to write expressions that need expensive numeric
or definitional evaluation (for example huge concrete powers). In contexts
with large unrelated expressions or heavy reductions, use `rates only`
to restrict the inputs analyzed.
-/
elab (name := rates) verb:(&"rates" <|> &"rates?") only:(&" only")?
    arg:(ppSpace colGt rate_arg)? hints:(rate_hints)? : tactic => do
  let verbose := verb.raw[0].isToken "rates?"
  closeMainGoalUsing ``rates fun goal _ => do
    let Γ ← getLCtx
    let e ← instantiateMVars goal
    if e.hasMVar then throwError "rates: solve goal metavariables first"
    let some g := ineq? (wh Γ e) | throwError "rates: expected inequality"
    let some ty := ty? g.α | throwError "rates: expected inequality over ℝ or ℕ"
    let mut hs := #[]
    let mut scales := #[]
    for d in Γ do
      unless d.isImplementationDetail do
        let tp ← instantiateMVars d.type
        if tp.isConstOf ``Rate then
          scales := scales.push d.toExpr
        else if only.isNone && !tp.hasMVar then
          hs := collect Γ 8 tp d.toExpr hs
    if let some arg := arg then
      let stx : Term ← match arg with
        | `(rate_arg| ($t)) => pure t
        | `(rate_arg| $x:ident) => pure x
        | _ => throwUnsupportedSyntax
      let s ← elabTermEnsuringType stx (some (mkConst ``Rate))
      let s ← instantiateMVars s
      if s.hasMVar then throwErrorAt stx "rates: expected a fully specified Rate"
      scales := #[s]
    if scales.isEmpty then throwError "rates: no Rate variable; supply it explicitly"
    if let some hints := hints then
      let `(rate_hints| [$ts,*]) := hints | throwUnsupportedSyntax
      for t in ts.getElems do
        let h ← instantiateMVars (← elabTerm t none)
        if h.hasMVar then throwErrorAt t "rates: unresolved hint metavariable"
        hs := collect Γ 8 (← instantiateMVars (← Meta.inferType h)) h hs
    let mut msgs := m!"rates could not bound the goal."
    for s in scales.reverse do
      match solve (mkConfig Γ s hs) hs ty g verbose with
      | .ok pr => return pr
      | .error msg => msgs := msgs ++ "\n" ++ msg
    unless verbose do msgs := msgs ++ "\nUse rates? for more detail."
    throwError msgs

end
end OAI.NumberTheory.Beal.Rate.Ladder
