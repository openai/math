module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.MathematicalPhysics.NewtonianGravity.Turn
public import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
public import OAI.MathematicalPhysics.NewtonianGravity.Directional

/-!
# Rotation calculus

Analytic dependence, Maurer–Cartan forms, Cayley density.

Work in ambient Cartesian coordinates for all derivatives. Formulas
for derivatives of maps with rotation-valued outputs recover the
whole derivative from the angular velocity, with respect to lab or
body frames. In particular, in Cayley coordinates we can form a
nonvanishing determinant using body angular velocity, and it transforms
as expected under left or right translation.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

public section
noncomputable section

namespace FastRotation

/-!
Optional shortcuts for typeclass search; all instances definitionally equal
to mathlib's. Assumes standard canonical structures throughout.
-/

@[expose] section

variable (d : ℕ)
local notation "E" => (V d →L[ℝ] V d)

scoped instance (priority := 1002) ring : NormedRing E := inferInstance
scoped instance (priority := 1002) : Ring E := (ring d).toRing
scoped instance (priority := 1002) : SeminormedRing E := (ring d).toSeminormedRing
scoped instance (priority := 1002) : Mul E := (ring d).toMul
scoped instance (priority := 1002) : One E := (ring d).toOne
scoped instance (priority := 1002) : Monoid E := (ring d).toMonoid
scoped instance (priority := 1002) normed : NormedAddCommGroup E :=
  (ring d).toNonUnitalNormedRing.toNormedAddCommGroup
scoped instance (priority := 1002) : SeminormedAddCommGroup E :=
  (normed d).toSeminormedAddCommGroup
scoped instance (priority := 1002) : Norm E := (normed d).toNorm
scoped instance (priority := 1002) : MetricSpace E := (normed d).toMetricSpace
scoped instance (priority := 1002) : PseudoMetricSpace E := (normed d).toPseudoMetricSpace
scoped instance (priority := 1002) : UniformSpace E := (normed d).toUniformSpace
scoped instance (priority := 1002) : TopologicalSpace E := UniformSpace.toTopologicalSpace
scoped instance (priority := 1002) : AddCommGroup E := (normed d).toAddCommGroup
scoped instance (priority := 1002) : AddCommMonoid E := (normed d).toAddCommMonoid
scoped instance (priority := 1002) : Add E := (normed d).toAdd
scoped instance (priority := 1002) : Zero E := (normed d).toZero
scoped instance (priority := 1002) : Sub E := (normed d).toSub
scoped instance (priority := 1002) : Neg E := (normed d).toNeg
scoped instance (priority := 1002) space : NormedAlgebra ℝ E := inferInstance
scoped instance (priority := 1002) : Algebra ℝ E := (space d).toAlgebra
scoped instance (priority := 1002) : NormedSpace ℝ E := (space d).toNormedSpace
scoped instance (priority := 1002) : Module ℝ E := (space d).toModule
scoped instance (priority := 1002) : SMul ℝ E := (space d).toSMul

end
end FastRotation

section

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastRotation RealInnerProductSpace
open ContinuousLinearMap Filter Topology
local notation "End" d:arg => V d →L[ℝ] V d

variable {d : ℕ} {R S : End d}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x v : E}

/-! ### Regularity -/

-- Real scalar specialization to keep instance inference light on concrete spaces.
lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngSmul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : E → ℝ} {f : E → F} (ha : AnalyticAt ℝ a x) (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => a y • f y) x :=
  ha.fun_smul hf

lemma analyticAt_wedgeMap (R : End d) : AnalyticAt ℝ wedgeMap R := by
  unfold wedgeMap
  refine Finset.analyticAt_fun_sum _ fun k _ => ?_
  change AnalyticAt ℝ (fun S : End d => smulRightL ℝ _ _ (EuclideanSpace.proj k)
    (wedge (S (EuclideanSpace.single (bivPair k).1 1))
      (S (EuclideanSpace.single (bivPair k).2 1)))) R
  refine AnalyticAt.ngClm ?_ _
  refine AnalyticAt.ngBilinear wedge ?_ ?_
  all_goals exact AnalyticAt.ngClmApply analyticAt_id analyticAt_const

lemma analyticAt_unitDir {u : V d} (h : u ≠ 0) : AnalyticAt ℝ unitDir u := by
  unfold unitDir
  exact AnalyticAt.ngSmul ((AnalyticAt.ngNorm analyticAt_id h).fun_inv (norm_ne_zero_iff.mpr h))
    analyticAt_id

private lemma rank {f : E → V d} (hf : AnalyticAt ℝ f x) (u : V d) :
    AnalyticAt ℝ (fun t => InnerProductSpace.rankOne ℝ (f t) u) x :=
  AnalyticAt.ngClm hf (smulRightL ℝ _ _ (innerSL ℝ u))

section
variable {f g : E → V d}

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngMkFrame (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x)
    (hd : d = 2 ∨ d = 3) :
    AnalyticAt ℝ (fun t => mkFrame (f t) (g t)) x := by
  rcases hd with rfl | rfl <;> unfold mkFrame
  · exact (rank hf _).fun_add (rank (AnalyticAt.ngClm hf perp) _)
  · exact ((rank hf _).fun_add (rank hg _)).fun_add (rank (AnalyticAt.ngBilinear (hf := hf) wedge hg) _)

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngGramRot (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x)
    (hd : d = 2 ∨ d = 3) (h : GramOK (f x) (g x)) :
    AnalyticAt ℝ (fun t => gramRot (f t) (g t)) x := by
  have he := (analyticAt_unitDir h.1).fun_comp hf
  rcases hd with rfl | rfl
  · simp only [gramRot_eq_two]
    exact AnalyticAt.ngMkFrame he analyticAt_const (.inl rfl)
  · simp only [gramRot_eq]
    refine AnalyticAt.ngMkFrame he ?_ (.inr rfl)
    refine AnalyticAt.fun_comp (analyticAt_unitDir (orthoRem_ne (h.2 rfl))) ?_
    exact hg.fun_sub (AnalyticAt.ngSmul (AnalyticAt.ngInner he hg) he)

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngShortestRot (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x)
    (h : 1 + ⟪f x, g x⟫ ≠ 0) :
    AnalyticAt ℝ (fun t => shortestRot (f t) (g t)) x := by
  have ha := AnalyticAt.ngClm (AnalyticAt.ngBilinear (hf := hf) wedge hg) spin
  unfold shortestRot
  exact (analyticAt_const.fun_add ha).fun_add
    (AnalyticAt.ngSmul ((analyticAt_const.fun_add (AnalyticAt.ngInner hf hg)).fun_inv h) (ha.fun_mul ha))

end

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngTurn {a : E → Biv d} {θ : E → ℝ}
    (ha : AnalyticAt ℝ a x) (hθ : AnalyticAt ℝ θ x) :
    AnalyticAt ℝ (fun t => turn (a t) (θ t)) x := by
  unfold turn
  have hs := AnalyticAt.ngClm ha spin
  exact (analyticAt_const.fun_add (AnalyticAt.ngSmul (Real.analyticAt_sin.fun_comp hθ) hs)).fun_add
    (AnalyticAt.ngSmul (analyticAt_const.fun_sub (Real.analyticAt_cos.fun_comp hθ)) (hs.fun_mul hs))

lemma analyticAt_turn (a : Biv d) (θ : ℝ) : AnalyticAt ℝ (turn a) θ :=
  AnalyticAt.ngTurn analyticAt_const analyticAt_id

lemma analyticAt_azimuth (d) (θ : ℝ) : AnalyticAt ℝ (azimuth d) θ :=
  analyticAt_turn _ _

lemma analyticAt_cayleyRot (a : Biv d) : AnalyticAt ℝ cayleyRot a := by
  unfold cayleyRot
  have hs := spin.analyticAt a
  refine analyticAt_const.fun_add (AnalyticAt.ngSmul ?_ (hs.fun_add (hs.fun_mul hs)))
  exact analyticAt_const.fun_div (analyticAt_const.fun_add (AnalyticAt.ngNormSq analyticAt_id))
    (by change 1 + ‖a‖ ^ 2 ≠ 0; positivity)

lemma analyticAt_cayleyDen (R : End d) : AnalyticAt ℝ cayleyDen R := by
  unfold cayleyDen
  refine (analyticAt_const.fun_add ?_).div_const
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact AnalyticAt.ngClm ((apply ℝ (V d) (axis d i)).analyticAt R) (EuclideanSpace.proj i)

lemma analyticAt_cayleyInv (h : cayleyDen R ≠ 0) : AnalyticAt ℝ cayleyInv R :=
  AnalyticAt.ngSmul ((analyticAt_cayleyDen R).fun_inv h) (unspin.analyticAt _)

lemma analyticAt_bodyMC (R : End d) : AnalyticAt ℝ bodyMC R := by
  unfold bodyMC
  refine AnalyticAt.ngClmComp analyticAt_const ?_
  refine AnalyticAt.ngClm ?_ _
  exact vadj.analyticAt R

/-! ### Maurer–Cartan forms -/

lemma bodyMC_apply (R A : End d) : bodyMC R A = unspin (vadj R * A) := rfl

lemma labMC_apply (R A : End d) : labMC R A = unspin (A * vadj R) := rfl

lemma wedgeMap_bodyMC (hR : IsOrth R) (A : End d) :
    wedgeMap R (bodyMC R A) = labMC R A := by
  rw [bodyMC_apply, labMC_apply, ← unspin_mul_vadj, ← mul_assoc R, hR.mul_vadj, one_mul]

lemma bodyMC_mul_left (hR : IsOrth R) (S A : End d) :
    bodyMC (R * S) (R * A) = bodyMC S A := by
  rw [bodyMC_apply, bodyMC_apply, vadj_mul_V, mul_assoc,
    ← mul_assoc (vadj R), hR.vadj_mul, one_mul]

lemma labMC_mul_right (hS : IsOrth S) (R A : End d) :
    labMC (R * S) (A * S) = labMC R A := by
  rw [labMC_apply, labMC_apply, vadj_mul_V, mul_assoc,
    ← mul_assoc S, hS.mul_vadj, one_mul]

lemma labMC_mul_left (R S A : End d) :
    labMC (R * S) (R * A) = wedgeMap R (labMC S A) := by
  rw [labMC_apply, labMC_apply, vadj_mul_V, ← unspin_mul_vadj]
  simp only [mul_assoc]

lemma bodyMC_mul_right (R S A : End d) :
    bodyMC (R * S) (A * S) = wedgeMap (vadj S) (bodyMC R A) := by
  rw [bodyMC_apply, bodyMC_apply, vadj_mul_V, ← unspin_mul_vadj, vadj_vadj]
  simp only [mul_assoc]

lemma bodyMC_vadj (R A : End d) : bodyMC (vadj R) (vadj A) = -labMC R A := by
  rw [bodyMC_apply, labMC_apply, ← unspin_vadj, vadj_mul_V]

lemma bodyMC_mul_spin (hR : IsOrth R) (a : Biv d) : bodyMC R (R * spin a) = a := by
  rw [bodyMC_apply, ← mul_assoc, hR.vadj_mul, one_mul, unspin_spin]

lemma labMC_spin_mul (hR : IsOrth R) (a : Biv d) : labMC R (spin a * R) = a := by
  rw [labMC_apply, mul_assoc, hR.mul_vadj, mul_one, unspin_spin]

section
variable {f g : E → End d} {A : End d}

lemma labMC_fderiv_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : IsOrth (g x)) (v : E) :
    labMC (f x * g x) (fderiv ℝ (fun t => f t * g t) x v) =
      labMC (f x) (fderiv ℝ f x v) + wedgeMap (f x) (labMC (g x) (fderiv ℝ g x v)) := by
  rw [((Dx.fderiv hf v).mul (.fderiv hg v)).eq, ContinuousLinearMap.map_add,
    labMC_mul_right h, labMC_mul_left]

lemma bodyMC_fderiv_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : IsOrth (f x)) (v : E) :
    bodyMC (f x * g x) (fderiv ℝ (fun t => f t * g t) x v) =
      wedgeMap (vadj (g x)) (bodyMC (f x) (fderiv ℝ f x v)) +
      bodyMC (g x) (fderiv ℝ g x v) := by
  rw [((Dx.fderiv hf v).mul (.fderiv hg v)).eq, ContinuousLinearMap.map_add,
    bodyMC_mul_right, bodyMC_mul_left h]

lemma Dx.spin_bodyMC (hf : Dx x v f A) (h : ∀ᶠ y in 𝓝 x, IsOrth (f y)) :
    spin (bodyMC (f x) A) = vadj (f x) * A := by
  rw [bodyMC_apply]
  apply spin_unspin_of_skew
  rw [vadj_mul_V, vadj_vadj, ← add_eq_zero_iff_eq_neg]
  exact (((hf.clm_comp vadj).mul hf).congr_of_eventuallyEq
    (g := fun _ => 1) (h.mono fun _ hy => hy.vadj_mul.symm)).eq.symm.trans (Dx.const ..).eq

lemma Dx.mul_spin_bodyMC (hf : Dx x v f A) (h : ∀ᶠ y in 𝓝 x, IsOrth (f y)) :
    f x * spin (bodyMC (f x) A) = A := by
  rw [hf.spin_bodyMC h, ← mul_assoc, h.self_of_nhds.mul_vadj, one_mul]

lemma Dx.spin_labMC (hf : Dx x v f A) (h : ∀ᶠ y in 𝓝 x, IsOrth (f y)) :
    spin (labMC (f x) A) = A * vadj (f x) := by
  rw [← wedgeMap_bodyMC h.self_of_nhds, spin_wedgeMap_eq, hf.mul_spin_bodyMC h]

lemma Dx.spin_labMC_mul (hf : Dx x v f A) (h : ∀ᶠ y in 𝓝 x, IsOrth (f y)) :
    spin (labMC (f x) A) * f x = A := by
  rw [hf.spin_labMC h, mul_assoc, h.self_of_nhds.vadj_mul, mul_one]

end

lemma dx_turn (hd : d = 2 ∨ d = 3) {a : Biv d} (ha : ‖a‖ = 1) (θ r : ℝ) :
    Dx θ r (turn a) (spin (r • a) * turn a θ) := by
  have h := Dx.id θ r
  refine (((h.sin.smul_const (spin a)).const_add 1).add
    ((h.cos.const_sub 1).smul_const (spin a * spin a))).congr ?_
  ext u : 1
  rw [add_apply, smul_apply, smul_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.map_smul, smul_apply, spin_turn hd ha]
  module

lemma hasDerivAt_turn (hd : d = 2 ∨ d = 3) {a : Biv d} (ha : ‖a‖ = 1) (θ : ℝ) :
    HasDerivAt (turn a) (spin a * turn a θ) θ := by
  simpa only [one_smul] using (dx_turn hd ha θ 1).hasDerivAt

lemma dx_azimuth (hd : d = 2 ∨ d = 3) (θ r : ℝ) :
    Dx θ r (azimuth d) (spin (r • north d) * azimuth d θ) :=
  dx_turn hd (norm_north hd) ..

/-! ### Cayley coordinates -/

@[expose] def cayleyMC (a : Biv d) : Biv d →L[ℝ] Biv d :=
  (bodyMC (cayleyRot a)).comp (fderiv ℝ cayleyRot a)

lemma cayleyDensity_eq (a : Biv d) : cayleyDensity a = |(cayleyMC a).det| := rfl

lemma mul_spin_cayleyMC (hd : d = 2 ∨ d = 3) (a b : Biv d) :
    cayleyRot a * spin (cayleyMC a b) = fderiv ℝ cayleyRot a b :=
  (Dx.fderiv (analyticAt_cayleyRot a).differentiableAt b).mul_spin_bodyMC
    (.of_forall fun y => (isRot_cayleyRot hd y).isOrth)

lemma fderiv_cayley_leftInverse (a : Biv d) :
    Function.LeftInverse (fderiv ℝ cayleyInv (cayleyRot a)) (fderiv ℝ cayleyRot a) := by
  have hf := (analyticAt_cayleyRot a).differentiableAt
  have hg := (analyticAt_cayleyInv (cayleyDen_cayleyRot_pos a).ne').differentiableAt
  intro b
  have h := ((Dx.fderiv hg _).comp (Dx.fderiv hf b)).eq
  simp only [cayleyInv_cayleyRot] at h
  exact h.symm.trans (Dx.id ..).eq

lemma cayleyMC_injective (hd : d = 2 ∨ d = 3) (a : Biv d) :
    Function.Injective (cayleyMC a) := by
  intro b c h
  apply (fderiv_cayley_leftInverse a).injective
  rw [← mul_spin_cayleyMC hd, ← mul_spin_cayleyMC hd, h]

lemma cayleyDensity_pos (hd : d = 2 ∨ d = 3) (a : Biv d) : 0 < cayleyDensity a := by
  rw [cayleyDensity_eq, abs_pos]
  refine (LinearMap.isUnit_det _ ?_).ne_zero
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  exact cayleyMC_injective hd a

lemma analyticAt_cayleyMC (a : Biv d) : AnalyticAt ℝ cayleyMC a :=
  let hf := analyticAt_cayleyRot a
  (AnalyticAt.ngClmComp ((analyticAt_bodyMC _).fun_comp hf)) hf.fderiv

lemma analyticAt_cayleyDensity (hd : d = 2 ∨ d = 3) (a : Biv d) :
    AnalyticAt ℝ cayleyDensity a :=
  AnalyticAt.ngAbs (AnalyticAt.ngDet (analyticAt_cayleyMC a)) (abs_pos.mp (cayleyDensity_pos hd a))

/-- Overlap density under left and/or right translation.
We give the formula directly in terms of a differentiable parameter change. -/
lemma cayleyDensity_change_lr (hR : IsOrth R) (hS : IsOrth S) {a : Biv d}
    {f : Biv d → Biv d} (hf : DifferentiableAt ℝ f a)
    (h : ∀ᶠ t in 𝓝 a, R * cayleyRot t * S = cayleyRot (f t)) :
    cayleyDensity (f a) * |(fderiv ℝ f a).det| = cayleyDensity a := by
  have e : cayleyMC (f a) * fderiv ℝ f a = wedgeMap (vadj S) * cayleyMC a := by
    ext b : 1
    have dc := Dx.fderiv (analyticAt_cayleyRot a).differentiableAt b
    have h₁ := ((dc.const_mul R).mul_const S).eq
    have dcf := (Dx.fderiv (analyticAt_cayleyRot (f a)).differentiableAt _).comp
      (Dx.fderiv hf b)
    have h₂ := (dcf.congr_of_eventuallyEq (g := fun t => R * cayleyRot t * S) h).eq
    rw [mul_apply_eq_comp, mul_apply_eq_comp, cayleyMC, comp_apply, ← h₂, h₁,
      ← h.self_of_nhds, bodyMC_mul_right, bodyMC_mul_left hR]
    rfl
  rw [cayleyDensity_eq, ← abs_mul, ← det_mul_V, e, det_mul_V, abs_mul,
    hS.vadj.isOrth_wedgeMap.abs_det, one_mul, cayleyDensity_eq]

lemma cayleyDensity_change (hR : IsOrth R) (hS : IsOrth S) {a : Biv d}
    {f : Biv d → Biv d} (hf : DifferentiableAt ℝ f a)
    (h : ∀ᶠ t in 𝓝 a, R * cayleyRot t = S * cayleyRot (f t)) :
    cayleyDensity (f a) * |(fderiv ℝ f a).det| = cayleyDensity a := by
  refine cayleyDensity_change_lr (hS.vadj.mul hR) .one hf ?_
  filter_upwards [h] with t ht
  rw [mul_one, mul_assoc, ht, ← mul_assoc, hS.vadj_mul, one_mul]

end

end

end

end OAI.MathematicalPhysics.NewtonianGravity
