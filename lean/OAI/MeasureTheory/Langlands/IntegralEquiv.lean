module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral equivalence

A tool for managing substitutions and absolute convergence simultaneously. To show
integral equivalence of vector-valued expressions it suffices to work with *nonnegative*
integrals. This helps with quotient integrals under a transformation law, when one wants
to keep track of a vector expression, not just its norm.
-/

public section

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal NNReal

open Filter

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {E : Type*} {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}

/-- Functions have the same integral against all continuous positively homogeneous tests.
In particular, for normed-space-valued functions this implies that one is Bochner-integrable
iff the other is (`integrable_iff`), and their integrals agree (`integral_eq`). -/
structure IntegralEquiv [TopologicalSpace E] [SMul ℝ≥0 E]
    (μ : Measure X) (f : X → E) (ν : Measure Y) (g : Y → E) : Prop where
  left : AEStronglyMeasurable f μ
  right : AEStronglyMeasurable g ν
  test : ∀ φ : E → ℝ≥0∞, Continuous φ →
    (∀ (c : ℝ≥0) x, φ (c • x) = c • φ x) →
    ∫⁻ x, φ (f x) ∂μ = ∫⁻ y, φ (g y) ∂ν

namespace IntegralEquiv

theorem lintegral_eq {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    (e : IntegralEquiv μ f ν g) : ∫⁻ x, f x ∂μ = ∫⁻ y, g y ∂ν :=
  e.test id continuous_id (by intros; rfl)

variable {f : X → E} {g : Y → E} {h : Z → E}

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lintegral_enorm (e : IntegralEquiv μ f ν g) :
    ∫⁻ x, ‖f x‖ₑ ∂μ = ∫⁻ y, ‖g y‖ₑ ∂ν :=
  e.test _ continuous_enorm (fun c x ↦ by
    rw [NNReal.smul_def, enorm_smul, ENNReal.smul_def]
    simp)

theorem integrable_iff (e : IntegralEquiv μ f ν g) : Integrable f μ ↔ Integrable g ν :=
  ⟨fun hf ↦ ⟨e.right, e.lintegral_enorm.symm.trans_lt hf.2⟩,
   fun hg ↦ ⟨e.left, e.lintegral_enorm.trans_lt hg.2⟩⟩

private theorem test_dual (e : IntegralEquiv μ f ν g) (L : E →L[ℝ] ℝ) :
    ∫⁻ x, ENNReal.ofReal (L (f x)) ∂μ = ∫⁻ y, ENNReal.ofReal (L (g y)) ∂ν :=
  e.test (fun x ↦ ENNReal.ofReal (L x)) (ENNReal.continuous_ofReal.comp L.continuous) (fun c x ↦ by
    rw [NNReal.smul_def, _root_.map_smul, smul_eq_mul, ENNReal.ofReal_mul c.coe_nonneg,
        ENNReal.smul_def]
    simp)

theorem integral_eq (e : IntegralEquiv μ f ν g) : ∫ x, f x ∂μ = ∫ y, g y ∂ν := by
  by_cases hc : CompleteSpace E
  swap
  · simp [integral, hc]
  by_cases hf : Integrable f μ
  swap
  · rw [integral_undef hf, integral_undef (e.integrable_iff.not.mp hf)]
  have hg := e.integrable_iff.mp hf
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  rw [← L.integral_comp_comm hf, ← L.integral_comp_comm hg,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (L.integrable_comp hf),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (L.integrable_comp hg),
    e.test_dual L]
  exact congrArg (fun t : ℝ≥0∞ ↦ _ - t.toReal) (e.test_dual (-L))

end Normed

variable [TopologicalSpace E] [SMul ℝ≥0 E]

theorem refl (hf : AEStronglyMeasurable f μ) : IntegralEquiv μ f μ f :=
  ⟨hf, hf, fun _ _ _ ↦ rfl⟩

@[symm] theorem symm (e : IntegralEquiv μ f ν g) : IntegralEquiv ν g μ f :=
  ⟨e.right, e.left, fun φ hc hs ↦ (e.test φ hc hs).symm⟩

theorem trans (e : IntegralEquiv μ f ν g) (e' : IntegralEquiv ν g ρ h) :
    IntegralEquiv μ f ρ h :=
  ⟨e.left, e'.right, fun φ hc hs ↦ (e.test φ hc hs).trans (e'.test φ hc hs)⟩

theorem congr_right (e : IntegralEquiv μ f ν g) {g' : Y → E} (hg : g =ᵐ[ν] g') :
    IntegralEquiv μ f ν g' :=
  ⟨e.left, e.right.congr hg, fun φ hc hs ↦
    (e.test φ hc hs).trans (lintegral_congr_ae (hg.fun_comp φ))⟩

theorem comp {F : Type*} [TopologicalSpace F] [SMul ℝ≥0 F]
    (e : IntegralEquiv μ f ν g) (p : E → F) (hp : Continuous p)
    (hs : ∀ (c : ℝ≥0) x, p (c • x) = c • p x) :
    IntegralEquiv μ (fun x ↦ p (f x)) ν (fun y ↦ p (g y)) := by
  exact ⟨hp.comp_aestronglyMeasurable e.left, hp.comp_aestronglyMeasurable e.right,
    fun φ hc hs' ↦ e.test _ (hc.comp hp) (by simp [hs, hs'])⟩

theorem measurePreserving {p : Y → X} (hp : MeasurePreserving p ν μ)
    (hf : AEStronglyMeasurable f μ) : IntegralEquiv μ f ν (fun y ↦ f (p y)) := by
  refine ⟨hf, hf.comp_measurePreserving hp, ?_⟩
  intro φ hc hs
  rw [← hp.map_eq] at hf ⊢
  exact lintegral_map' (hc.comp_aestronglyMeasurable hf).aemeasurable hp.measurable.aemeasurable

theorem map {p : Y → X} (hp : Measurable p) (hf : StronglyMeasurable f) :
    IntegralEquiv (ν.map p) f ν (fun y ↦ f (p y)) :=
  measurePreserving ⟨hp, rfl⟩ hf.aestronglyMeasurable

theorem withDensity {w : X → ℝ≥0} (hw : Measurable w)
    (hf : StronglyMeasurable f)
    (hm : StronglyMeasurable fun x ↦ w x • f x) :
    IntegralEquiv (μ.withDensity (fun x ↦ w x)) f μ (fun x ↦ w x • f x) := by
  refine ⟨hf.aestronglyMeasurable, hm.aestronglyMeasurable, ?_⟩
  intro φ hc hs
  rw [lintegral_withDensity_eq_lintegral_mul _ hw.coe_nnreal_ennreal]
  · simp [hs, ENNReal.smul_def]
  · exact (hc.comp_stronglyMeasurable hf).measurable

instance : ContinuousConstSMul ℝ≥0 ℝ≥0∞ :=
  ⟨fun _ ↦ ENNReal.continuous_const_mul ENNReal.coe_ne_top⟩

theorem smul_measure [ContinuousConstSMul ℝ≥0 E] (c : ℝ≥0)
    (hf : AEStronglyMeasurable f μ) :
    IntegralEquiv (c • μ) f μ (fun x ↦ c • f x) := by
  refine ⟨hf.smul_measure c, hf.const_smul _, ?_⟩
  intro φ hc hs
  rw [lintegral_smul_measure]
  simp_rw [hs]
  exact (lintegral_const_mul' c _ ENNReal.coe_ne_top).symm

/-- Integral equivalence on slices. -/
theorem prod [SFinite ν] [SFinite ρ] {F : X × Y → E} {G : X × Z → E}
    (hF : AEStronglyMeasurable F (μ.prod ν)) (hG : AEStronglyMeasurable G (μ.prod ρ))
    (e : ∀ᵐ x ∂μ, IntegralEquiv ν (fun y ↦ F (x, y)) ρ (fun z ↦ G (x, z))) :
    IntegralEquiv (μ.prod ν) F (μ.prod ρ) G := by
  refine ⟨hF, hG, ?_⟩
  intro φ hc hs
  rw [lintegral_prod _ (hc.comp_aestronglyMeasurable hF).aemeasurable,
      lintegral_prod _ (hc.comp_aestronglyMeasurable hG).aemeasurable]
  exact lintegral_congr_ae (e.mono fun x hx ↦ hx.test φ hc hs)

end IntegralEquiv

end OAI.MeasureTheory.Langlands
