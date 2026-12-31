module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Basis

/-!
# Interval calculations on small vectors

For working with explicit coordinates and estimates on the polar cap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false

open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

namespace Sizes
public section
variable [Zoom]

theorem size_le {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    (x : X) (c : K) :
    size x ≤ c ↔ 0 ≤ c ∧ ∀ i, |Cart.coord x i| ≤ c := by
  let := Fintype.ofFinite (Cart.Index X)
  simp only [Cart.size, Finset.sup'_le_iff, Finset.mem_univ, true_implies, Option.forall,
    Option.elim_none, Option.elim_some]

theorem size_vec_le {ι : Type} [Finite ι] (x : ι → K) (c : K) :
    size x ≤ c ↔ 0 ≤ c ∧ ∀ i, |x i| ≤ c := by
  rw [size_le]
  exact and_congr_right fun _ => ⟨fun h i => h ⟨i, ()⟩, fun h j => h j.fst⟩

theorem scalar (x : K) : size x = |x| := by
  rw [le_antisymm_iff, size_le]
  exact ⟨⟨abs_nonneg _, fun _ => le_rfl⟩, ((size_le x _).mp le_rfl).2 ()⟩

theorem two (x : Fin 2 → K) : size x = max |x 0| |x 1| := by
  apply eq_of_forall_ge_iff
  intro c
  rw [max_le_iff, size_vec_le, Fin.forall_fin_two]
  exact and_iff_right_of_imp fun h => (abs_nonneg _).trans h.1

theorem three (x : Fin 3 → K) :
    size x = max |x 0| (max |x 1| |x 2|) := by
  apply eq_of_forall_ge_iff
  intro c
  rw [max_le_iff, max_le_iff, size_vec_le, Fin.forall_fin_succ, Fin.forall_fin_two]
  exact and_iff_right_of_imp fun h => (abs_nonneg _).trans h.1

theorem four (x : Fin 4 → K) :
    size x = max |x 0| (max |x 1| (max |x 2| |x 3|)) := by
  apply eq_of_forall_ge_iff
  intro c
  rw [max_le_iff, max_le_iff, max_le_iff, size_vec_le, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_two]
  exact and_iff_right_of_imp fun h => (abs_nonneg _).trans h.1

theorem dot3 (u v : Fin 3 → K) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := Fin.sum_univ_three _

/-- Hint for the orientation factor. -/
theorem sign (b : Bool) : |(bitSign b : K)| = 1 := by cases b <;> simp [bitSign]

theorem orient (B : Bay K) (z : V4 K) (i : Fin 4) :
    B.orient z i =
      ![bitSign B.south * z 0, z 1, bitSign B.south * z 2, bitSign B.south * z 3] i := by
  unfold Bay.orient bitSign
  split <;> simp only [one_mul, neg_mul]
  fin_cases i <;> rfl

end
end Sizes

meta section

namespace VBrace
open Lean Meta Elab Tactic

/-- Some whitelist steps for reducing formulas at coordinates. -/
def builtins : Array Name := #[
  ``Matrix.vecCons, ``Fin.cons, ``Fin.cases,
  ``Prod.fst, ``Prod.snd, ``id,
  ``put, ``y, ``J, ``a, ``Tools.norm, ``Tools.secant, ``Tools.radius, ``Tools.rt,
  ``Bay.r, ``Bay.R, ``rp, ``Bay.h,
  ``HAdd.hAdd, ``Add.add, ``HSub.hSub, ``Sub.sub, ``HMul.hMul, ``Mul.mul,
  ``Neg.neg, ``HSMul.hSMul, ``SMul.smul]

structure Config where
  z : Expr
  extra : NameSet := {}
  unfoldLet : Array FVarId := #[]

abbrev Result := Option (Expr × Option Expr)

/-- A single step, at some K expression not matched by the scalar primitive ops. -/
def reduce (cfg : Config) (e : Expr) : MetaM Result := withDefault do
  let head := e.getAppFn
  if let some id := head.fvarId? then
    if cfg.unfoldLet.contains id then
      if let some value := (← id.getDecl).value? then
        return some (mkAppN value e.getAppArgs, none)
    return none
  let next ← withConfig (fun c => { c with zetaDelta := false, proj := .yesWithDelta })
    (whnfCore e)
  if next != e then return some (next, none)
  let some n := head.constName? | return none
  let k := e.getAppNumArgs
  if n == ``Matrix.vecCons && k == 5 then
    if let some ⟨_, i⟩ ← getFinValue? e.appArg! then
      let mut spine := e.appFn!
      for j in [:i.val+1] do
        unless spine.isAppOfArity ``Matrix.vecCons 4 do break
        if j == i.val then
          let x := spine.appFn!.appArg!
          if ← isDefEq e x then return some (x, none)
        spine := spine.appArg!
  if cfg.extra.contains n || builtins.contains n ||
      (n == ``OfNat.ofNat && k > 3) || (n == ``Zero.zero && k > 2) then
    if let some next ← unfoldDefinition? e then
      if next != e then return some (next, none)
  return none

/-- Apply a lemma with leading Zoom. -/
def applyLemma (c : Config) (e : Expr) (n : Name) (args : Array Expr) : MetaM Result := do
  let mut pf := mkApp (mkConst n) c.z
  let mut t ← inferType pf
  for arg in args do
    let .forallE _ dom b _ := t | return none
    unless ← isDefEq dom (← inferType arg) do return none
    t := b.instantiate1 arg
    pf := mkApp pf arg
  let some (_, lhs, rhs) := t.eq? | return none
  unless ← isDefEq e lhs do return none
  return some (rhs, some pf)

def dim? (v : Expr) : MetaM (Option Nat) := do
  let .forallE _ ι _ _ ← whnf (← inferType v) | return none
  let some n := (← whnf ι).app1? ``Fin | return none
  let some k ← getNatValue? n | return none
  if ← isDefEq n (mkNatLit k) then return some k else return none

def hook (c : Config) : Brace.Engine.Hook := fun e => do
  if let some n := e.getAppFn.constName? then
    if !c.extra.contains n then
      let args := e.getAppArgs
      if n == ``Cart.size then
        if let some v := args.back? then
          let th := match ← dim? v with
            | some 2 => ``Sizes.two
            | some 3 => ``Sizes.three
            | some 4 => ``Sizes.four
            | _ => ``Sizes.scalar
          return ← applyLemma c e th #[v]
      if n == ``dotProduct && args.size ≥ 2 then
        let u := args[args.size-2]!
        if let some th := (← dim? u).bind dotLemma then
          return ← applyLemma c e th #[u, args.back!]
      if n == ``Bay.orient then
        return ← applyLemma c e ``Sizes.orient (args.extract (args.size-3))
  reduce c e
where
  dotLemma n := [``dot2, ``Sizes.dot3, ``dot4][n-2]?

def hint (pf : Expr) : MetaM (Array Expr) := withReducible do
  let some (_, lhs, _) := (← instantiateMVars (← inferType pf)).eq? | return #[pf]
  let some n ← dim? lhs | return #[pf]
  unless n ≤ 4 do return #[pf]
  (Array.range n).mapM fun i => do
    let j ← mkNumeral (mkApp (mkConst ``Fin) (mkNatLit n)) i
    mkCongrFun pf j

def cfg (names : Array Ident) : TacticM Config := do
  let z ← synthInstance (mkConst ``Zoom)
  let mut c := { z }
  for name in names do
    if let some (.fvar id, []) ← resolveLocalName name.getId then
      discard <| Term.addTermInfo name (.fvar id)
      c := { c with unfoldLet := c.unfoldLet.push id }
    else
      let n ← realizeGlobalConstNoOverloadWithInfo name
      c := { c with extra := c.extra.insert n }
  return c

/-- Like `brace`, for polar-cap estimates. Also understands
`Cart.size` (on K or vectors of length 2-4), dot products, vector
arithmetic and some basic chart operations, by expanding into components
(see `VBrace.builtins`). You can give extra definitions to unfold.
For `Bay.orient`, it uses the sign, so you may want `Sizes.sign`.
Allows also individual hints of vector equality.

Costs can rise with complicated expressions; try to use tactically.

```lean
namespace ADS.Ext.Relay.Pole
open ZoomCalc Cart
variable [Zoom]

example (u : V2 K) (h : size u ≤ 1) :
    size (J u) ≤ 1 := by vbrace [h]

example (u : V2 K) (h : size u ≤ 1) :
    size (-u + (2 : K) • J u - 0) ≤ 3 := by vbrace [h]

example (u : V2 K) (h : gloss.norm u ≤ 1) :
    size u ≤ 1 := by vbrace [h]

example (B : Bay K) (he : Brace.Initial 10 B.e)
    (hp : B.p = B.e^2) (hs : Brace.Below 10 B.e B.s)
    (u v : V4 K) (hu : size u ≤ 1) (d : size (u-v) ≤ B.e) :
    size (B.cart gloss u - B.cart gloss v) ≤ 2 * B.e := by
  vbrace expanding [Bay.cart, Bay.cartesian] [Sizes.sign B.south, hp, hu, d] he hs
end ADS.Ext.Relay.Pole
```
-/
scoped syntax &"vbrace" (" !")? (ppSpace &"expanding" " [" ident,* "]")? (" [" term,* "]")?
  (ppSpace colGt term:max)* : tactic

elab_rules : tactic
| `(tactic| vbrace $[!%$v]? $[expanding [$ns,*]]? $[[$hs,*]]? $ss*) => do
  closeMainGoalUsing `vbrace fun goal _ => do
    let ss ← ss.mapM (elabTerm · none)
    let c ← cfg (ns.map (·.getElems) |>.getD #[])
    let hs ← ((hs.map (·.getElems) |>.getD #[]).mapM fun h => do
      hint (← elabTerm h none))
    Brace.solve (hook c) v.isSome goal ss hs.flatten

end VBrace
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
