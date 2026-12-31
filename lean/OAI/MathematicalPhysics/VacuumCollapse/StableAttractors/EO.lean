module

public import Mathlib.Data.ENat.Basic
public meta import Lean.Elab.Tactic.Omega.Frontend

/-!
# Linear arithmetic on derivative orders

Linear inequalities in `ℕ∞`. Idea for refuting a system of positive
inequalities: propagate finiteness from strict inequalities, backwards
through weak inequalities, and both ways through sums. Refute if this
forces `⊤` finite. Otherwise send the inequalities between known finite
expressions to omega. This reduction makes sense because (abstracting
to a free system) if there is a solution to the latter problem, one can
set any atoms not forced finite to `⊤` and satisfy the entire system.

We do not aim for completeness. This is for small expressions like
derivative orders, at standard instances.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO

noncomputable section

set_option autoImplicit false

theorem sumEq (a b : ℕ∞) (m n : ℕ) (ha : a = m) (hb : b = n) :
    a + b = (↑(m + n) : ℕ∞) := by rw [ha, hb, ENat.natCast_add]

theorem valEq (a : ℕ∞) (h : a < ⊤) : a = a.toNat := (ENat.natCast_toNat h.ne).symm

theorem fin (a : ℕ∞) (m : ℕ) (ha : a = m) : a < ⊤ := ha ▸ ENat.natCast_lt_top _

theorem ltLeft (a b : ℕ∞) (h : a + b < ⊤) : a < ⊤ := (ENat.add_lt_top.mp h).1

theorem ltRight (a b : ℕ∞) (h : a + b < ⊤) : b < ⊤ := (ENat.add_lt_top.mp h).2

theorem ltNat (a b : ℕ∞) (m n : ℕ) (ha : a = m) (hb : b = n) (h : a < b) : m < n :=
  ENat.natCast_lt_natCast.mp (ha ▸ hb ▸ h)

theorem leNat (a b : ℕ∞) (m n : ℕ) (ha : a = m) (hb : b = n) (h : a ≤ b) : m ≤ n :=
  ENat.natCast_le_natCast.mp (ha ▸ hb ▸ h)

theorem seed (a b : ℕ∞) (h : a < b) : a < ⊤ := lt_of_lt_of_le h le_top

theorem step (a b : ℕ∞) (h : a ≤ b) (hb : b < ⊤) : a < ⊤ := lt_of_le_of_lt h hb

theorem clash (h : (⊤ : ℕ∞) < ⊤) : False := (lt_irrefl _ h)

theorem ofNe (a : ℕ∞) (h : a ≠ ⊤) : a < ⊤ := lt_top_iff_ne_top.mpr h

theorem closeLT (a b : ℕ∞) (h : b ≤ a → False) : a < b := lt_of_not_ge h
theorem closeLE (a b : ℕ∞) (h : b < a → False) : a ≤ b := le_of_not_gt h

end

meta section
open Lean Meta Elab Tactic

structure Edge where
  a : Expr
  b : Expr
  strict : Bool
  pf : Expr

inductive Shape
  | cast (n : Expr)
  | add (a b : Expr)
  | atom

def shape (e : Expr) : Shape :=
  if e.isAppOfArity ``Nat.cast 3 then .cast e.appArg!
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := e.appFn!.appArg!.rawNatLit? then .cast (mkNatLit n)
    else .atom
  else if e.isAppOfArity ``HAdd.hAdd 6 &&
      (e.getArg! 0).isConstOf ``ENat && (e.getArg! 1).isConstOf ``ENat then
    .add e.appFn!.appArg! e.appArg!
  else .atom

/-- On atoms, proofs of `a < ⊤`. -/
abbrev Known := Std.HashMap Expr Expr

/-- If `e` known finite, return `m` and a proof `e = ↑m`. -/
partial def val? (k : Known) (e : Expr) : Option (Expr × Expr) := do
  match shape e with
  | .atom =>
    let pf ← k[e]?
    return (mkApp (mkConst ``ENat.toNat) e, mkApp2 (mkConst ``valEq) e pf)
  | .cast n =>
    return (n, mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``ENat) e)
  | .add a b =>
    let (m, ha) ← val? k a
    let (n, hb) ← val? k b
    return (mkNatAdd m n, mkApp6 (mkConst ``sumEq) a b m n ha hb)

partial def mark (k : Known) (e pf : Expr) : Known :=
  match shape e with
  | .atom => if k.contains e then k else k.insert e pf
  | .cast _ => k
  | .add a b =>
    let k := mark k a (mkApp3 (mkConst ``ltLeft) a b pf)
    mark k b (mkApp3 (mkConst ``ltRight) a b pf)

def propagate (k : Known) (h : Edge) : Known :=
  if (val? k h.a).isSome then k
  else if h.strict then mark k h.a (mkApp3 (mkConst ``seed) h.a h.b h.pf)
  else
    match val? k h.b with
    | some (m, hm) =>
      let hb := mkApp3 (mkConst ``fin) h.b m hm
      mark k h.a (mkApp4 (mkConst ``step) h.a h.b h.pf hb)
    | none => k

def lower? (k : Known) (h : Edge) : Option Expr := do
  let (m, hm) ← val? k h.a
  let (n, hn) ← val? k h.b
  let lemmaName := if h.strict then ``ltNat else ``leNat
  return mkApp7 (mkConst lemmaName) h.a h.b m n hm hn h.pf

-- Guard the recursion in case the input contains huge sums with sharing.

partial def costCheck : Expr → Nat → Option Nat
  | _, 0 => none
  | e, c+1 =>
    if let .add a b := shape e then costCheck a c >>= costCheck b else some c

def relations := #[``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Eq, ``Ne]

def parse? (t pf : Expr) : MetaM (Option (List Edge)) := do
  let some op := t.getAppFn.constName? | return none
  unless relations.contains op &&
    t.getAppNumArgs >= 3 && (t.getArg! 0).isConstOf ``ENat do return none
  let a := t.appFn!.appArg!
  let b := t.appArg!
  unless (costCheck a 512).isSome && (costCheck b 512).isSome do return none
  if op == ``LE.le then return some [⟨a, b, false, pf⟩]
  if op == ``LT.lt then return some [⟨a, b, true, pf⟩]
  if op == ``GE.ge then return some [⟨b, a, false, pf⟩]
  if op == ``GT.gt then return some [⟨b, a, true, pf⟩]
  if op == ``Eq then return some [
    ⟨a, b, false, ← mkAppM ``le_of_eq #[pf]⟩,
    ⟨b, a, false, ← mkAppM ``ge_of_eq #[pf]⟩]
  if b.isAppOfArity ``Top.top 2 then
    return some [⟨a, b, true, mkApp2 (mkConst ``ofNe) a pf⟩]
  return none

def natRel (t : Expr) : Bool :=
  if let some op := t.getAppFn.constName? then
    relations.contains op &&
      t.getAppNumArgs >= 3 && (t.getArg! 0).isConstOf ``Nat
  else false

def saturate (edges : Array Edge) : MetaM Known := do
  let mut k := {}
  -- Each successful pass gets at least one new edge with finite LHS.
  for _ in [0:edges.size] do
    Core.checkSystem "enat_omega"
    let n := k.size
    k := edges.foldl propagate k
    if k.size == n then break
  return k

def clash? (k : Known) : Option Expr := Id.run do
  for (e, pf) in k do
    if e.isAppOfArity ``Top.top 2 then return some (mkApp (mkConst ``clash) pf)
  return none

def refute (goal : Edge) : MetaM Expr := do
  if let some pf := clash? (propagate {} goal) then return pf
  let mut edges := #[goal]
  let mut nats := #[]
  for h in ← getLCtx do
    if h.isImplementationDetail || h.toExpr == goal.pf then continue
    let t := (← instantiateMVars h.type).consumeMData.headBeta
    if t.hasExprMVar then continue
    if let some more ← parse? t h.toExpr then
      edges := more.foldl Array.push edges
    else if natRel t then nats := nats.push h.toExpr
  let k ← saturate edges
  if let some pf := clash? k then return pf
  let facts := edges.filterMap (lower? k) ++ nats
  let m ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
  Omega.omega facts.toList m.mvarId!
  instantiateMVars m

def prove (t : Expr) : MetaM Expr := do
  unless (t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``LT.lt 4) &&
    (t.getArg! 0).isConstOf ``ENat && !t.hasExprMVar do
    throwError "expected ≤ or < on ℕ∞ without metavariables"
  let a := t.appFn!.appArg!
  let b := t.appArg!
  unless (costCheck a 512).isSome && (costCheck b 512).isSome do
    throwError "sum too large"
  let strict := t.isAppOf ``LE.le
  let finish := mkApp2 (mkConst (if strict then ``closeLE else ``closeLT)) a b
  let ftype ← inferType finish
  let lam ← withLocalDeclD `h ftype.bindingDomain!.bindingDomain! fun h => do
    mkLambdaFVars #[h] (← refute ⟨b, a, strict, h⟩)
  return mkApp finish lam

/-- Prove a derivative-order inequality `a ≤ b` or `a < b` by linear arithmetic
on ℕ∞ and omega on ℕ. Supports addition and ℕ casts; uses local inequalities
or equalities on ℕ∞ and ℕ. Uses syntactic atom matching; assumes standard instances. -/
scoped elab "enat_omega" : tactic => liftMetaFinishingTactic fun g => g.withContext do
  let pf ← withNewMCtxDepth <| prove (← instantiateMVars (← g.getType)).consumeMData.headBeta
  g.assign pf

end

example (a b c : ℕ∞) (n : ℕ) (h : a + n ≤ b) (h' : b < c) :
    a + n + 1 ≤ c := by enat_omega

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
