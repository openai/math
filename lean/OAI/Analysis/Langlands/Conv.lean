module

public import OAI.Analysis.Langlands.ConvBasic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini properties of convolutions

Integral formulas, L¹ bounds, associativity.
-/

@[expose] public section

namespace OAI.Analysis.Langlands
open MeasureTheory MeasureTheory.Measure TopologicalSpace Function Filter Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    {μ ν : Measure G} [IsMulLeftInvariant μ] [SFinite μ]

section measConv

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : G → E}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasure ν]

theorem IsSignal.integrable_measConv_prod (hf : IsSignal f) :
    Integrable (fun p ↦ f (p.2⁻¹ * p.1)) (μ.prod ν) := by
  have hm : Measurable (fun p : G × G ↦ f (p.2⁻¹ * p.1)) :=
    hf.measurable.comp (measurable_snd.inv.mul measurable_fst)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨.of_forall fun y ↦ (hf.comp_homeomorph (.mulLeft y⁻¹)).integrable, ?_⟩
  simp_rw [integral_mul_left_eq_self (fun x ↦ ‖f x‖)]
  exact integrable_const _

variable [NormedSpace ℝ E]

theorem IsSignal.measConv_integrable (hf : IsSignal f) : Integrable (Langlands.measConv ν f) μ :=
  hf.integrable_measConv_prod.integral_prod_left

theorem integral_measConv [CompleteSpace E] (hf : IsSignal f) :
    ∫ x, measConv ν f x ∂μ = ν.real univ • ∫ x, f x ∂μ := by
  unfold measConv
  rw [integral_integral_swap]
  · simp_rw [integral_mul_left_eq_self f, integral_const]
  · exact hf.integrable_measConv_prod

omit [SecondCountableTopology E] in
theorem integral_norm_measConv_le (hf : IsSignal f) :
    ∫ x, ‖measConv ν f x‖ ∂μ ≤ ν.real univ * ∫ x, ‖f x‖ ∂μ := by
  rw [← smul_eq_mul, ← integral_measConv hf.norm]
  exact integral_mono_of_nonneg (.of_forall fun x ↦ norm_nonneg _) hf.norm.measConv_integrable
    (.of_forall fun x ↦ norm_integral_le_integral_norm _)

end measConv

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {f g h : G → 𝕜}
    [IsFiniteMeasureOnCompacts μ]

theorem integrable_mulConv_prod [SFinite ν] (hm : Measurable f) (hf : Integrable f ν)
    (hg : IsSignal g) :
    Integrable (fun p ↦ f p.2 * g (p.2⁻¹ * p.1)) (μ.prod ν) := by
  rw [integrable_prod_iff']
  · refine ⟨.of_forall fun y ↦ ?_, ?_⟩
    · exact ((hg.comp_homeomorph (.mulLeft y⁻¹)).integrable (μ := μ)).const_mul (f y)
    · simp_rw [norm_mul, integral_const_mul, integral_mul_left_eq_self (fun x ↦ ‖g x‖)]
      exact hf.norm.mul_const _
  · exact ((hm.comp measurable_snd).mul
      (hg.measurable.comp (measurable_snd.inv.mul measurable_fst))).aestronglyMeasurable

theorem IsSignal.integrable_mulConv_prod (hf : IsSignal f) (hg : IsSignal g) :
    Integrable (fun p ↦ f p.2 * g (p.2⁻¹ * p.1)) (μ.prod μ) :=
  Langlands.integrable_mulConv_prod hf.measurable hf.integrable hg

theorem integral_mulConv (hf : IsSignal f) (hg : IsSignal g) :
    ∫ x, mulConv μ f g x ∂μ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  unfold mulConv
  rw [integral_integral_swap]
  · simp_rw [integral_const_mul, integral_mul_left_eq_self g, integral_mul_const]
  · exact hf.integrable_mulConv_prod hg

theorem integral_norm_mulConv_le (hf : IsSignal f) (hg : IsSignal g) :
    ∫ x, ‖mulConv μ f g x‖ ∂μ ≤ (∫ x, ‖f x‖ ∂μ) * ∫ x, ‖g x‖ ∂μ := by
  rw [← integral_mulConv hf.norm hg.norm]
  exact integral_mono (hf.mulConv hg).integrable.norm (hf.norm.mulConv hg.norm).integrable
    (norm_mulConv_le_mulConv_norm hf hg)

theorem mulConv_assoc' [SFinite ν] (hm : Measurable f) (hf : Integrable f ν)
    (hg : IsSignal g) (hh : IsSignal h) :
    mulConv μ (mulConv ν f g) h = mulConv ν f (mulConv μ g h) := by
  ext x
  rw [mulConv_apply, mulConv_apply]
  simp_rw [mulConv_apply, ← integral_mul_const]
  rw [integral_integral_swap]
  · refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_mul_left_eq_self _ y]
    simp only [inv_mul_cancel_left, mul_inv_rev, mul_assoc]
  · obtain ⟨C, hC⟩ := hh.bdd
    exact (integrable_mulConv_prod hm hf hg).mul_bdd
      (hh.measurable.comp (measurable_fst.inv.mul_const _)).aestronglyMeasurable
      (.of_forall fun p ↦ hC _)

theorem mulConv_assoc (hf : IsSignal f) (hg : IsSignal g) (hh : IsSignal h) :
    mulConv μ (mulConv μ f g) h = mulConv μ f (mulConv μ g h) :=
  mulConv_assoc' hf.measurable hf.integrable hg hh

theorem measConv_mulConv_assoc [IsFiniteMeasure ν] (hg : IsSignal g) (hh : IsSignal h) :
    mulConv μ (measConv ν g) h = measConv ν (mulConv μ g h) := by
  have he (u : G → 𝕜) : measConv ν u = mulConv ν (fun _ ↦ 1) u := by
    ext; simp only [measConv, mulConv, one_mul]
  rw [he, he]
  exact mulConv_assoc' measurable_const (integrable_const _) hg hh

end OAI.Analysis.Langlands
