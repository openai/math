module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.JustLinear
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Convenience tactics for Einstein polynomials

Here we specialize `polyrel` to some common relations:

* `polylinear`: prove a formula linear.
* `polysmooth`: prove it smooth.
* `polygraph`: pass a ring hom through it.

As for `polyrel`, use on goals without
metavariables and with simple, well-behaved rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Relations -/

open scoped Tactic

section
variable (X R : Type*) [CommRing R] [Algebra ℚ R] [AddCommMonoid X] [Module R X]

/-- For proving linearity. At degree 0 the family is the given constant,
at degree 1 it's linear, above that no condition. -/
def linearity : PolyRel X R R := JustLinear.poly {
  base f a := f = fun _ => a
  linear f _ := IsLinearMap R f
  zero := rfl
  zero_linear := (0 : X →ₗ[R] R).isLinear
  rat _ := rfl
  add := by rintro _ _ _ _ rfl rfl; rfl
  add_linear hf hg := (hf.mk' _ + hg.mk' _).isLinear
  mul := by rintro _ _ _ _ rfl rfl; rfl
  mul_linear := by
    rintro _ _ a _ rfl hg
    exact (a • hg.mk' _).isLinear
}

variable {X R}

lemma lin_zero (a : R) : (linearity X R).rel 0 (fun _ => a) a := rfl

lemma lin_one {f : X → R} {a : R} (h : IsLinearMap R f) :
    (linearity X R).rel 1 f a := h

lemma lin_root {f : X → R} (h : (linearity X R).rel 1 f (f 0)) :
    IsLinearMap R f := h

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (R : Type) [NormedCommRing R] [NormedAlgebra ℝ R] [Algebra ℚ R]

/-- For proving smoothness (ignores degree and RHS). -/
def reg (k : ℕ∞) (x : E) : PolyRel E R R where
  rel _ f _ := CAt k f x
  zero _ := contDiffAt_const
  rat _ := contDiffAt_const
  add hf hg := hf.add hg
  mul hf hg := hf.mul hg

variable {R} {k : ℕ∞} {x : E}

lemma reg_const {c a : R} {d : ℤ} :
    (reg R k x).rel d (fun _ => c) a := show CAt k (fun _ => c) x from contDiffAt_const

lemma reg_leaf {f : E → R} {a : R} {d : ℤ} (h : CAt k f x) :
    (reg R k x).rel d f a := h

lemma reg_root {f : E → R} (h : (reg R k x).rel 0 f (f x)) :
    CAt k f x := h

end

section
variable {R S Hom : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  [FunLike Hom R S] [RingHomClass Hom R S] (φ : Hom)

/-- Graph of a homomorphism. -/
def graph : PolyRel Unit R S where
  rel _ f a := φ (f ()) = a
  zero _ := map_zero φ
  rat := (φ : R →+* S).map_rat_algebraMap
  add hf hg := by rw [map_add, hf, hg]
  mul hf hg := by rw [map_mul, hf, hg]

lemma graph_root {x : R} {y : S} (h : (graph φ).rel 0 (fun _ => x) y) : φ x = y := h

open DualNumber

lemma fst_root {x : R[ε]} {y : R}
    (h : (graph (TrivSqZeroExt.fstHom ℚ R R)).rel 0 (fun _ => x) y) : x.fst = y := h

lemma inl_root {x : R} {y : R[ε]}
    (h : (graph (TrivSqZeroExt.inlHom R R)).rel 0 (fun _ => x) y) :
    TrivSqZeroExt.inl x = y := h

end

/-! ## Helpers for arrays -/

section
variable {R X Y Z ι : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y] [AddCommMonoid Z] [Module R Z]

lemma lin_pi {f : X → ι → Y} (h : ∀ i, IsLinearMap R (fun x => f x i)) :
    IsLinearMap R f :=
  (LinearMap.pi fun i => (h i).mk' _).isLinear

lemma lin_id : IsLinearMap R (fun x : X => x) := LinearMap.id.isLinear

variable (R)

lemma lin_proj (f : X → ι → Y) (i : ι) (hf : IsLinearMap R f) :
    IsLinearMap R (fun x => f x i) :=
  ((LinearMap.proj i).comp (hf.mk' _)).isLinear

lemma lin_fst (f : X → Y × Z) (hf : IsLinearMap R f) :
    IsLinearMap R (fun x => (f x).1) :=
  ((LinearMap.fst ..).comp (hf.mk' _)).isLinear

lemma lin_snd (f : X → Y × Z) (hf : IsLinearMap R f) :
    IsLinearMap R (fun x => (f x).2) :=
  ((LinearMap.snd ..).comp (hf.mk' _)).isLinear

end

section
variable {X Y Z ι : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {k : ℕ∞} {x : X}

lemma reg_pi {f : X → ι → Y} (h : ∀ i, CAt k (fun x => f x i) x) :
    CAt k f x :=
  contDiffAt_pi.mpr h

lemma reg_id : CAt k (fun x => x) x := contDiffAt_id

variable (k x)

lemma reg_proj (f : X → ι → Y) (i : ι) (hf : CAt k f x) :
    CAt k (fun x => f x i) x :=
  contDiffAt_pi.mp hf i

lemma reg_fst (f : X → Y × Z) (hf : CAt k f x) :
    CAt k (fun x => (f x).1) x := hf.fst

lemma reg_snd (f : X → Y × Z) (hf : CAt k f x) :
    CAt k (fun x => (f x).2) x := hf.snd

end

-- When all slots are constrained to the same weight, can skip
-- case-splitting on the slot index.

variable {X R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
variable (P : PolyRel X R S)

-- Namespace gives separate lemma names (not the default global
-- `foo.polyrel` names); `slotHint` will supply them on demand.

polyweights Inp.mk w [w, w, w, w] : w := by polyrel
polyweights Data.mk w [w, w, w, w] : w := by polyrel

end
end

public meta section
set_option autoImplicit false

open Lean Meta Elab Lean.Elab.Tactic Lean.Meta.Tactic
namespace Tactic

/-- Hint for `Inp.mk` and `Data.mk`: if slot index not known, it's
probably more productive to assume inputs related at uniform weight
than to try reduction. -/
def slotHint (_ r : Expr) : MetaM (Option Name) := do
  let r := r.headBeta
  let n? :=
    if r.isAppOfArity ``ER.Inp.mk 6 then some ``Inp.mk.polyrel
    else if r.isAppOfArity ``ER.Data.mk 6 then some ``Data.mk.polyrel
    else none
  let some n := n? | return none
  if ← isConstructorApp r.appArg! then return none
  return some n

def flatConfig : RelConfig where
  flat := true
  first := slotHint

/-- Like `polyrel`, but skip slot-splitting and default weights to zero.
For ungraded relations this can speed things up. -/
scoped elab "polyrel0" : tactic => liftMetaTactic (runCore flatConfig)

/-- For a goal `φ _ = _` with φ a ring hom, pass through polynomial
formulas and try reflexivity. -/
scoped macro "polygraph " φ:term : tactic =>
  `(tactic| (refine graph_root $φ ?_; polyrel0 <;> try rfl))

/-- `polygraph` specialization for dual numbers (`_.fst = _`). -/
scoped macro "polyfst" : tactic => `(tactic| (refine fst_root ?_; polyrel0 <;> try rfl))

/-- `polygraph` specialization for dual numbers (`TrivSqZeroExt.inl _ = _`). -/
scoped macro "polyinl" : tactic => `(tactic| (refine inl_root ?_; polyrel0 <;> try rfl))

/-- For a unary predicate such as linearity or smoothness:

* descend through Pi codomains to the scalar case;
* turn goal into relation;
* run polyrel with last-hint converting unrecognized leaves back
  to predicate;
* for such leaves, undo trailing projections of the results and try
  to close by identity/assumption.
-/
private structure Unary where
  /-- Parse goal as predicate of `X→Y` function, plus parameters. -/
  view : Expr → Option (Expr × Expr × Expr × Array Expr)
  cfg : RelConfig
  descend : Name
  start : Name
  proj : Name
  fst : Name
  snd : Name
  id : Name

private def body (f : Expr) : MetaM Expr := do
  return (← Core.betaReduce (.app f (.bvar 0))).consumeMData

private def peel (u : Unary) (m : MVarId) (X f : Expr) (params : Array Expr) :
    MetaM (List MVarId) := do
  let v ← body f
  if v == .bvar 0 then return ← m.applyConst u.id
  let lam := mkLambda `x .default X
  if v.isAppOfArity ``Prod.fst 3 then
    return ← m.apply (← mkAppM u.fst (params.push (lam v.appArg!)))
  if v.isAppOfArity ``Prod.snd 3 then
    return ← m.apply (← mkAppM u.snd (params.push (lam v.appArg!)))
  if let .app fn arg := v then
    unless arg.hasLooseBVars do
      return ← m.apply (← mkAppM u.proj (params ++ #[lam fn, arg]))
  failure

private def parseGoal (u : Unary) (m : MVarId) := do
  return u.view (← instantiateMVars (← m.getType)).consumeMData

private partial def finish (u : Unary) (m : MVarId) :
    MetaM (List MVarId) := withIncRecDepth <| m.withContext do
  if ← m.isAssignedOrDelayedAssigned then return []
  let some (X, _, f, ps) ← parseGoal u m | return [m]
  if ← withImplicit m.assumptionCore then return []
  if let some ms ← observing? (peel u m X f ps) then
    return ← ms.flatMapM (finish u)
  return [m]

private partial def runUnary (u : Unary) (m : MVarId) :
    MetaM (List MVarId) := withIncRecDepth <| m.withContext do
  let some (_, Y, _, _) ← parseGoal u m | throwError "unexpected goal type"
  if (← whnf Y).isForall then
    let [p] ← m.applyConst u.descend | throwError "failed to descend array"
    return ← runUnary u (← p.intro1P).2
  let [p] ← m.applyConst u.start | throwError "failed to convert to PolyRel"
  let ms ← runCore u.cfg p
  ms.flatMapM (finish u)

private def linear : Unary where
  view e := do
    let_expr IsLinearMap R X Y _ _ _ _ _ f := e | return ← none
    return (X, Y, f, #[R])
  cfg := {
    first := slotHint
    last := fun f _ => do
      return some (if (← body f).hasLooseBVars then ``lin_one else ``lin_zero)
  }
  descend := ``lin_pi
  start := ``lin_root
  proj := ``lin_proj
  fst := ``lin_fst
  snd := ``lin_snd
  id := ``lin_id

private def smooth : Unary where
  view e := do
    let_expr CAt X Y _ _ _ _ k f x := e | return ← none
    return (X, Y, f, #[k, x])
  cfg := {
    flat := true
    first := fun f r => do
      if !(← body f).hasLooseBVars then return some ``reg_const
      slotHint f r
    last := fun _ _ => pure (some ``reg_leaf)
  }
  descend := ``reg_pi
  start := ``reg_root
  proj := ``reg_proj
  fst := ``reg_fst
  snd := ``reg_snd
  id := ``reg_id

/-- For a goal `IsLinearMap R _` on an array of polynomials. -/
scoped elab "polylinear" : tactic => liftMetaTactic (runUnary linear)

/-- For a goal `CAt _ _ _` on an array of polynomials. -/
scoped elab "polysmooth" : tactic => liftMetaTactic (runUnary smooth)

end Tactic
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel
