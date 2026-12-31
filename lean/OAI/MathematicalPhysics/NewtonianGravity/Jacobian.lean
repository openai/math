module

public import OAI.MathematicalPhysics.NewtonianGravity.Carries
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Jacobian across spaces

`jac` is the absolute determinant with the volume normalizations of both spaces. We
extend change of variables to this setting. The main lemma,
`piecewiseCarries_of_contDiffAt`, is an area-formula version.

For linear maps we use uniqueness of Haar measure up to a scalar; comparing
volumes of the ball identifies it. Product and triangular laws for `jac`
are proved directly by volume (a shear preserves volume by Fubini).
For nonlinear maps we transfer Mathlib's Jacobian results via a linear
equivalence. We use the classical endomorphism change of variables both
on IFT neighborhoods and on the critical part (where image volume is zero).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter MeasureTheory
open scoped Topology ENNReal FastNormed

open Module

/-!
### Optional TC speedup

For this library over abstract unbundled spaces (hence the separate FastBox
optimization is inapplicable). In product-space Jacobian calculations, repeatedly
synthesizing even a few common instances for the products can dominate build
time. Use direct paths in finite dimension (canonical structures as usual).
-/

namespace FastProdVol

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

scoped instance (priority := 1000) : FiniteDimensional ℝ (E × F) := inferInstance

scoped instance (priority := 1000)
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] :
    BorelSpace (E × F) := inferInstance

scoped instance (priority := 1000)
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)] :
    Measure.IsAddHaarMeasure (volume : Measure (E × F)) := inferInstance

end FastProdVol

open scoped FastProdVol

section Linear
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Bundle a CLM as an equivalence given bijectivity. -/
@[expose] def clEquivOfBijective (L : E →L[ℝ] F) (h : Function.Bijective L) : E ≃L[ℝ] F :=
  (LinearEquiv.ofBijective L.toLinearMap h).toContinuousLinearEquiv

private theorem bijective_of_surjective {L : E →L[ℝ] F}
    (hd : finrank ℝ E ≤ finrank ℝ F) (h : Function.Surjective L) :
    Function.Bijective L :=
  have he := hd.antisymm (LinearMap.finrank_le_finrank_of_surjective (f := L.toLinearMap) h)
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he
    (f := L.toLinearMap)).mpr h, h⟩

end Linear

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F]
  [FiniteDimensional ℝ F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasureSpace G]
  [FiniteDimensional ℝ G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasureSpace H]
  [FiniteDimensional ℝ H] [BorelSpace H] [Measure.IsAddHaarMeasure (volume : Measure H)]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace E] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [Measure.IsAddHaarMeasure (volume : Measure F)] in
theorem jac_nonneg (L : E →L[ℝ] F) : 0 ≤ jac L := by
  classical
  rw [jac_def]
  exact ite_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) le_rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace E] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [Measure.IsAddHaarMeasure (volume : Measure F)] in
theorem jac_of_not_bijective {L : E →L[ℝ] F} (h : ¬Function.Bijective L) : jac L = 0 := by
  classical
  rw [jac_def, ite_eq_right h]

omit [BorelSpace E] in
private theorem real_ball_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne

-- Keep the full space assumptions for a uniform API.
set_option linter.unusedSectionVars false in
theorem jac_eq_of_volume_image {L : E →L[ℝ] F} (hL : Function.Bijective L)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ s, volume (L '' s) = ENNReal.ofReal c * volume s) :
    jac L = c := by
  classical
  rw [jac_def, ite_eq_left hL, div_eq_iff real_ball_pos.ne', measureReal_def, h,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  rfl

private theorem jac_bijective {L : E →L[ℝ] F} (h : Function.Bijective L) :
    0 < jac L ∧ ∀ s, volume (L '' s) = ENNReal.ofReal (jac L) * volume s := by
  let e := clEquivOfBijective L h
  let ν := volume.map e.symm
  have : Measure.IsAddHaarMeasure ν := e.symm.isAddHaarMeasure_map _
  let c := ν.addHaarScalarFactor volume
  have hc : 0 < (c : ℝ) := ν.addHaarScalarFactor_pos_of_isAddHaarMeasure volume
  have hi (s) : volume (L '' s) = ENNReal.ofReal c * volume s := by
    have he : MeasurableEmbedding e.symm :=
      e.symm.continuous.measurable.measurableEmbedding e.symm.injective
    change volume (e '' s) = _
    rw [e.image_eq_preimage_symm, ← he.map_apply]
    change ν s = _
    have hν : ν = c • volume := ν.isAddLeftInvariant_eq_smul _
    rw [hν, Measure.smul_apply, ENNReal.ofReal_coe_nnreal]
    rfl
  rw [jac_eq_of_volume_image h hc.le hi]
  exact ⟨hc, hi⟩

theorem jac_pos {L : E →L[ℝ] F} : 0 < jac L ↔ Function.Bijective L :=
  ⟨fun h => by_contra fun h' => h.ne' (jac_of_not_bijective h'),
    fun h => (jac_bijective h).1⟩

theorem volume_image_linear (h : finrank ℝ E ≤ finrank ℝ F) (L : E →L[ℝ] F)
    (s : Set E) : volume (L '' s) = ENNReal.ofReal (jac L) * volume s := by
  by_cases hL : Function.Bijective L
  · exact (jac_bijective hL).2 s
  rw [jac_of_not_bijective hL, ENNReal.ofReal_zero, zero_mul]
  have hn : LinearMap.range L.toLinearMap ≠ ⊤ :=
    fun he => hL (bijective_of_surjective h (LinearMap.range_eq_top.mp he))
  exact measure_mono_null (image_subset_range ..) (volume.addHaar_submodule _ hn)

theorem jac_finrank {L : E →L[ℝ] F} (h : 0 < jac L) :
    finrank ℝ E = finrank ℝ F :=
  (clEquivOfBijective L (jac_pos.mp h)).toLinearEquiv.finrank_eq

theorem jac_of_finrank_ne (hd : finrank ℝ E ≠ finrank ℝ F) (L : E →L[ℝ] F) :
    jac L = 0 :=
  (jac_nonneg L).eq_or_lt.elim Eq.symm fun h => (hd (jac_finrank h)).elim

theorem jac_test {L : E →L[ℝ] F} (hd : finrank ℝ E ≤ finrank ℝ F)
    {s : Set E} (hs : 0 < volume.real s) {c : ℝ} (hc : 0 ≤ c)
    (h : volume (L '' s) = ENNReal.ofReal c * volume s) :
    jac L = c := by
  rw [volume_image_linear hd] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (jac_nonneg _),
    ENNReal.toReal_ofReal hc] at h'
  exact mul_right_cancel₀ hs.ne' h'

theorem jac_eq_abs_det (L : E →L[ℝ] E) : jac L = |L.det| :=
  jac_test le_rfl real_ball_pos (abs_nonneg _) (volume.addHaar_image_continuousLinearMap L _)

@[simp] theorem jac_id : jac (ContinuousLinearMap.id ℝ E) = 1 := by
  rw [jac_eq_abs_det]
  exact (congrArg abs LinearMap.det_id).trans abs_one

private theorem jac_comp_eq (h₁ : finrank ℝ E = finrank ℝ F)
    (h₂ : finrank ℝ F = finrank ℝ G)
    (M : F →L[ℝ] G) (L : E →L[ℝ] F) :
    jac (M.comp L) = jac M * jac L := by
  apply jac_test (h₁.trans h₂).le real_ball_pos (mul_nonneg (jac_nonneg _) (jac_nonneg _))
  rw [ContinuousLinearMap.coe_comp, image_comp, volume_image_linear h₂.le,
    volume_image_linear h₁.le, ENNReal.ofReal_mul (jac_nonneg _), mul_assoc]

theorem jac_comp (h : finrank ℝ E = finrank ℝ F) (M : F →L[ℝ] G) (L : E →L[ℝ] F) :
    jac (M.comp L) = jac M * jac L := by
  by_cases h' : finrank ℝ F = finrank ℝ G
  · exact jac_comp_eq h h' M L
  rw [jac_of_finrank_ne (h ▸ h' : finrank ℝ E ≠ finrank ℝ G),
    jac_of_finrank_ne h', zero_mul]

theorem jac_comp' (h : finrank ℝ F = finrank ℝ G) (M : F →L[ℝ] G) (L : E →L[ℝ] F) :
    jac (M.comp L) = jac M * jac L := by
  by_cases h' : finrank ℝ E = finrank ℝ F
  · exact jac_comp_eq h' h M L
  rw [jac_of_finrank_ne (h ▸ h' : finrank ℝ E ≠ finrank ℝ G),
    jac_of_finrank_ne h', mul_zero]

theorem jac_symm (L : E ≃L[ℝ] F) : jac (L.symm : F →L[ℝ] E) = (jac (L : E →L[ℝ] F))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← jac_comp L.toLinearEquiv.finrank_eq]
  have e : (L.symm : F →L[ℝ] E).comp (L : E →L[ℝ] F) = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext L.symm_apply_apply
  rw [e, jac_id]

@[fun_prop] theorem continuous_jac : Continuous (jac : (E →L[ℝ] F) → ℝ) := by
  by_cases hd : finrank ℝ E = finrank ℝ F
  · let e : F ≃L[ℝ] E := (LinearEquiv.ofFinrankEq F E hd.symm).toContinuousLinearEquiv
    let A := (e : F →L[ℝ] E)
    have hn : 0 < jac A := jac_pos.mpr e.bijective
    have he : jac = fun L : E →L[ℝ] F => (jac A)⁻¹ * |(A.comp L).det| := by
      funext L
      rw [← jac_eq_abs_det, jac_comp hd, inv_mul_cancel_left₀ hn.ne']
    have hc : Continuous (fun L : E →L[ℝ] F => A.comp L) :=
      continuous_const.clm_comp continuous_id
    rw [he]
    exact (ContinuousLinearMap.continuous_det.comp hc).abs.const_mul _
  · rw [show jac = fun _ : E →L[ℝ] F => 0 from funext (jac_of_finrank_ne hd)]
    exact continuous_const

theorem jac_eq_one_of_map_volume {L : E →L[ℝ] F} (hL : Function.Bijective L)
    (h : volume.map L = volume) :
    jac L = 1 := by
  have hd := jac_finrank (jac_pos.mpr hL)
  have he := L.continuous.measurable.measurableEmbedding hL.1
  apply jac_test hd.le real_ball_pos zero_le_one
  rw [← h, he.map_apply, hL.1.preimage_image, ENNReal.ofReal_one, one_mul]

@[simp] theorem jac_prodComm :
    jac (ContinuousLinearEquiv.prodComm ℝ E F : E × F →L[ℝ] F × E) = 1 :=
  jac_eq_one_of_map_volume (ContinuousLinearEquiv.prodComm ℝ E F).bijective Measure.prod_swap

@[simp] theorem jac_prodAssoc :
    jac (ContinuousLinearEquiv.prodAssoc ℝ E F G : (E × F) × G →L[ℝ] E × F × G) = 1 :=
  jac_eq_one_of_map_volume (ContinuousLinearEquiv.prodAssoc ℝ E F G).bijective
    volume_preserving_prodAssoc.map_eq

@[simp] theorem jac_prodMap (A : E →L[ℝ] G) (B : F →L[ℝ] H) :
    jac (A.prodMap B) = jac A * jac B := by
  by_cases h : Function.Bijective (A.prodMap B)
  · have hd := jac_finrank (jac_pos.mpr h)
    obtain ⟨hA, hB⟩ : Function.Bijective A ∧ Function.Bijective B := Prod.map_bijective.mp h
    apply jac_test hd.le real_ball_pos (mul_nonneg (jac_nonneg _) (jac_nonneg _))
    change volume (Prod.map A B '' Metric.ball (0, 0) 1) = _ * volume (Metric.ball (0, 0) 1)
    rw [← ball_prod_same, prodMap_image_prod, Measure.volume_eq_prod, Measure.prod_prod,
      (jac_bijective hA).2, (jac_bijective hB).2, mul_mul_mul_comm,
      ENNReal.ofReal_mul (jac_nonneg _)]
    rw [Measure.volume_eq_prod E F, Measure.prod_prod]
  · rw [jac_of_not_bijective h]
    by_cases hA : Function.Bijective A
    · rw [jac_of_not_bijective (L := B) (fun hB => h (hA.prodMap hB)), mul_zero]
    · rw [jac_of_not_bijective hA, zero_mul]

private theorem exists_shear (C : G →L[ℝ] H) :
    ∃ S : G × H →L[ℝ] G × H, jac S = 1 ∧ ∀ z, S z = (z.1, C z.1 + z.2) := by
  let π := ContinuousLinearMap.fst ℝ G H
  let S := π.prod (C.comp π + ContinuousLinearMap.snd ℝ G H)
  refine ⟨S, jac_eq_one_of_map_volume (bijective_of_surjective le_rfl ?_) ?_, fun _ => rfl⟩
  · rintro ⟨x, y⟩
    exact ⟨(x, -C x + y), Prod.ext rfl (add_neg_cancel_left _ _)⟩
  · exact ((MeasurePreserving.id volume).skew_product (g := fun x y => C x + y)
      (((C.continuous.comp continuous_fst).add continuous_snd).measurable)
      (.of_forall fun x => (measurePreserving_add_left volume (C x)).map_eq)).map_eq

theorem jac_lower_triangular (hd : finrank ℝ E = finrank ℝ G)
    (L : E × F →L[ℝ] G × H) (A : E →L[ℝ] G) (B : F →L[ℝ] H)
    (h₁ : ∀ z, (L z).1 = A z.1) (h₂ : ∀ y, (L (0, y)).2 = B y) :
    jac L = jac A * jac B := by
  by_cases h : Function.Bijective A
  · let e := clEquivOfBijective A h
    let C := ((ContinuousLinearMap.snd ℝ G H).comp L).comp
      ((ContinuousLinearMap.inl ℝ E F).comp (e.symm : G →L[ℝ] E))
    obtain ⟨S, hS, he⟩ := exists_shear C
    have eq : L = S.comp (A.prodMap B) := by
      refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
      rw [ContinuousLinearMap.comp_apply, he]
      refine Prod.ext (h₁ _) ?_
      change (L (x, y)).2 = (L (e.symm (e x), 0)).2 + B y
      rw [e.symm_apply_apply, ← h₂, ← Prod.snd_add, ← map_add]
      simp
    rw [eq, jac_comp' rfl, hS, one_mul, jac_prodMap]
  · have hn : ¬Function.Bijective L := fun hL => h (bijective_of_surjective hd.le fun y => by
      obtain ⟨z, hz⟩ := hL.2 (y, 0)
      exact ⟨z.1, (h₁ z).symm.trans (congrArg Prod.fst hz)⟩)
    rw [jac_of_not_bijective hn, jac_of_not_bijective h, zero_mul]

theorem jac_upper_triangular (hd : finrank ℝ F = finrank ℝ H)
    (L : E × F →L[ℝ] G × H) (A : E →L[ℝ] G) (B : F →L[ℝ] H)
    (h₁ : ∀ x, (L (x, 0)).1 = A x) (h₂ : ∀ z, (L z).2 = B z.2) :
    jac L = jac A * jac B := by
  let s := ContinuousLinearEquiv.prodComm ℝ F E
  let r := ContinuousLinearEquiv.prodComm ℝ G H
  have h : jac ((r : _ →L[ℝ] _).comp (L.comp (s : _ →L[ℝ] _))) = jac B * jac A :=
    jac_lower_triangular hd _ _ _ (fun z => h₂ (s z)) h₁
  rw [jac_comp' r.toLinearEquiv.finrank_eq, jac_comp s.toLinearEquiv.finrank_eq,
    jac_prodComm, jac_prodComm, one_mul, mul_one, mul_comm (jac B)] at h
  exact h

theorem jac_smul (c : ℝ) (L : E →L[ℝ] F) :
    jac (c • L) = |c| ^ finrank ℝ E * jac L := by
  let D := ContinuousLinearMap.id ℝ E
  have eq : c • L = L.comp (c • D) :=
    ContinuousLinearMap.ext fun x => (L.map_smul c x).symm
  rw [eq, jac_comp rfl, jac_eq_abs_det]
  change _ * |LinearMap.det (c • (LinearMap.id : E →ₗ[ℝ] E))| = _
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, mul_comm]

theorem jac_le (L : E →L[ℝ] F) {c : ℝ} (hc : ‖L‖ ≤ c) :
    jac L ≤ volume.real (Metric.ball (0 : F) 1) / volume.real (Metric.ball (0 : E) 1)
      * c ^ finrank ℝ E := by
  classical
  have hc₀ := (norm_nonneg _).trans hc
  by_cases h : Function.Bijective L
  · have hd := jac_finrank (jac_pos.mpr h)
    rw [jac_def, ite_eq_left h, mul_comm (_ / _) _, ← mul_div_assoc, hd,
      ← Measure.addHaar_real_closedBall _ 0 hc₀]
    refine div_le_div_of_nonneg_right (measureReal_mono ?_ measure_closedBall_lt_top.ne)
      real_ball_pos.le
    rintro _ ⟨x, hx, rfl⟩
    apply mem_closedBall_zero_iff.mpr
    exact (L.le_of_opNorm_le hc x).trans
      (mul_le_of_le_one_right hc₀ (mem_ball_zero_iff.mp hx).le)
  · rw [jac_of_not_bijective h]
    exact mul_nonneg (div_nonneg real_ball_pos.le real_ball_pos.le) (pow_nonneg hc₀ _)

theorem le_jac (L : E ≃L[ℝ] F) {c : ℝ} (hc : ‖(L.symm : F →L[ℝ] E)‖ ≤ c) :
    volume.real (Metric.ball (0 : F) 1) / volume.real (Metric.ball (0 : E) 1)
      * c⁻¹ ^ finrank ℝ E ≤ jac (L : E →L[ℝ] F) := by
  have hp : 0 < jac (L : E →L[ℝ] F) := jac_pos.mpr L.bijective
  have hh := jac_le _ hc
  rw [jac_symm] at hh
  have hi := (inv_le_inv₀ ((inv_pos.mpr hp).trans_le hh) (inv_pos.mpr hp)).mpr hh
  rwa [mul_inv, inv_div, ← inv_pow, ← L.toLinearEquiv.finrank_eq, inv_inv] at hi

theorem volume_image_zero (hd : finrank ℝ E < finrank ℝ F)
    {g : E → F} {s : Set E} (hg : DifferentiableOn ℝ g s) :
    volume (g '' s) = 0 := by
  obtain ⟨a, hi⟩ := finrank_le_iff_exists_linearMap.mp hd.le
  obtain ⟨b, he⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let A := a.toContinuousLinearMap
  let B := b.toContinuousLinearMap
  have hBA : LeftInvOn B A s := fun x _ => DFunLike.congr_fun he x
  have hn : volume (A '' s) = 0 := by
    rw [volume_image_linear hd.le, jac_of_finrank_ne hd.ne, ENNReal.ofReal_zero, zero_mul]
  have hm : MapsTo B (A '' s) s := mapsTo_iff_image_subset.mpr hBA.image_image.le
  have heq : (g ∘ B) '' A '' s = g '' s := by rw [image_comp, hBA.image_image]
  rw [← heq]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hg.comp B.differentiable.differentiableOn hm) hn

theorem continuousOn_jac {s : Set E} {g : E → F} (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x) :
    ContinuousOn (fun x => jac (fderiv ℝ g x)) s :=
  continuous_jac.comp_continuousOn fun x hx =>
    ((hg x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt

private theorem piecewiseCarries_endo
    {s : Set E} (hs : MeasurableSet s) {g : E → E} (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x) :
    PiecewiseCarries (volume.withDensity (fun x => ENNReal.ofReal (jac (fderiv ℝ g x))))
      volume g s := by
  -- Split into the critical part (both measures zero) and IFT charts.
  let j (x) := jac (fderiv ℝ g x)
  let t := s ∩ j ⁻¹' Ioi 0
  have ht : MeasurableSet t :=
    (measurable_restrict_iff hs).mp (continuousOn_jac hg).domRestrict.measurable measurableSet_Ioi
  have hd (x) (hx : x ∈ s) := ((hg x hx).differentiableAt one_ne_zero).hasFDerivAt
  have hc : ContinuousOn g s := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  apply PiecewiseCarries.split t
  · rw [inter_eq_self_of_subset_right (show t ⊆ s from inter_subset_left)]
    refine PiecewiseCarries.of_locally fun x hx => ?_
    let e := clEquivOfBijective (fderiv ℝ g x) (jac_pos.mp hx.2)
    have he : HasFDerivAt g (e : E →L[ℝ] E) x := hd x hx.1
    let p := (hg x hx.1).toOpenPartialHomeomorph g he one_ne_zero
    refine ⟨p.source, p.open_source.mem_nhds
      ((hg x hx.1).mem_toOpenPartialHomeomorph_source he one_ne_zero), ?_⟩
    have hm := ht.inter p.open_source.measurableSet
    have := hm.standardBorel
    have hsub : t ∩ p.source ⊆ s := inter_subset_left.trans inter_subset_left
    have hi : InjOn g (t ∩ p.source) := p.injOn.mono inter_subset_right
    refine Carries.piecewiseCarries ⟨hm,
      (hc.mono hsub).domRestrict.measurable.measurableEmbedding (injOn_iff_injective.mp hi),
      fun u hu hum => ?_⟩
    rw [withDensity_apply _ hum]
    simp only [jac_eq_abs_det]
    exact (lintegral_abs_det_fderiv_eq_addHaar_image volume hum
      (fun y hy => (hd y (hsub (hu hy))).hasFDerivWithinAt) (hi.mono hu)).symm
  · have hz : ∫⁻ x in s \ t, ENNReal.ofReal (j x) = 0 := by
      rw [← lintegral_zero]
      refine setLIntegral_congr_fun (hs.diff ht) fun x hx => ENNReal.ofReal_of_nonpos ?_
      exact le_of_not_gt fun h => hx.2 ⟨hx.1, h⟩
    refine .of_null (hs.diff ht) (hc.mono sdiff_subset).domRestrict.measurable
      ((withDensity_apply _ (hs.diff ht)).trans hz) ?_
    simp only [j, jac_eq_abs_det] at hz
    exact nonpos_iff_eq_zero.mp ((addHaar_image_le_lintegral_abs_det_fderiv volume
      (hs.diff ht) (fun y hy => (hd y hy.1).hasFDerivWithinAt)).trans_eq hz)

theorem carries_linear {L : E →L[ℝ] F} (h : Function.Bijective L) :
    Carries (ENNReal.ofReal (jac L) • volume) volume L univ := by
  have he := L.continuous.measurable.measurableEmbedding h.1
  refine ⟨MeasurableSet.univ, he.comp (MeasurableEmbedding.subtype_coe MeasurableSet.univ),
    fun t _ _ => ?_⟩
  rw [(jac_bijective h).2, Measure.smul_apply, smul_eq_mul]

/-- Change of variables, including the measure-zero image case for lower-dimensional
source. Apply `PiecewiseCarries.carries` for injective restrictions. -/
theorem piecewiseCarries_of_contDiffAt (hd : finrank ℝ E ≤ finrank ℝ F)
    {s : Set E} (hs : MeasurableSet s) {g : E → F} (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x) :
    PiecewiseCarries (volume.withDensity (fun x ↦ ENNReal.ofReal (jac (fderiv ℝ g x))))
      volume g s := by
  rcases hd.lt_or_eq with hlt | hd
  · have hc : DifferentiableOn ℝ g s := fun x hx =>
      ((hg x hx).differentiableAt one_ne_zero).differentiableWithinAt
    refine .of_null hs hc.continuousOn.domRestrict.measurable ?_ (volume_image_zero hlt hc)
    simp only [withDensity_apply _ hs, jac_of_finrank_ne hlt.ne,
      ENNReal.ofReal_zero, lintegral_zero]
  let e := (LinearEquiv.ofFinrankEq E F hd).toContinuousLinearEquiv
  let L := (e : E →L[ℝ] F)
  let f := e.symm ∘ g
  have hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x :=
    fun x hx => e.symm.contDiff.contDiffAt.comp x (hg x hx)
  have he : L ∘ f = g := funext fun x => e.apply_symm_apply _
  rw [← he]
  refine (carries_linear (L := L) e.bijective).piecewiseCarries.comp ?_
    (mapsTo_univ _ _)
  rw [← withDensity_const]
  refine (piecewiseCarries_endo hs hf).withDensity_mul
    (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_jac hf)).domRestrict.measurable
    (fun _ _ => ENNReal.ofReal_lt_top) (fun x hx => ?_)
  rw [fderiv_comp x L.differentiableAt ((hf x hx).differentiableAt one_ne_zero),
    L.fderiv, jac_comp rfl, ENNReal.ofReal_mul (jac_nonneg _), mul_comm]

end OAI.MathematicalPhysics.NewtonianGravity
