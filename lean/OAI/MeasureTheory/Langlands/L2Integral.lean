module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! ## Integrating L²-valued functions pointwise -/

public section

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [SFinite ν]
  {𝕜 : Type*} [RCLike 𝕜]

lemma ae_integral_L2_of_integrable {v : Y → Lp 𝕜 2 μ} (hv : Integrable v ν)
    {f : Y → X → 𝕜} (hf : Integrable (Function.uncurry f) (ν.prod μ))
    (hvf : ∀ᵐ y ∂ν, v y =ᵐ[μ] f y) :
    (∫ y, v y ∂ν : Lp 𝕜 2 μ) =ᵐ[μ] fun x => ∫ y, f y x ∂ν := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq
  · exact (Lp.memLp _).integrable (by norm_num)
  · exact hf.integral_prod_right
  · intro s hs hfin
    rw [← integral_integral_swap, ← L2.inner_indicatorConstLp_one hs hfin.ne, ← integral_inner hv]
    · apply integral_congr_ae
      filter_upwards [hvf] with y hy
      rw [L2.inner_indicatorConstLp_one]
      exact integral_congr_ae (ae_restrict_of_ae hy)
    · exact hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)

lemma integral_norm_L2_le (w : Lp 𝕜 2 μ) :
    ∫ x, ‖w x‖ ∂μ ≤ ‖w‖ * (μ Set.univ ^ (2⁻¹ : ℝ)).toReal := by
  rw [Lp.norm_def, integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable w),
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable w), ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
  · refine ENNReal.mul_ne_top (Lp.memLp w).eLpNorm_ne_top ?_
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top μ _)).ne
  · have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
      (Lp.aestronglyMeasurable w)
    norm_num at this ⊢
    exact this

lemma ae_integral_L2 {v : Y → Lp 𝕜 2 μ} (hv : Integrable v ν)
    {f : Y → X → 𝕜} (hf : AEStronglyMeasurable (Function.uncurry f) (ν.prod μ))
    (hvf : ∀ᵐ y ∂ν, v y =ᵐ[μ] f y) :
    (∫ y, v y ∂ν : Lp 𝕜 2 μ) =ᵐ[μ] fun x => ∫ y, f y x ∂ν := by
  refine ae_integral_L2_of_integrable hv ((integrable_prod_iff hf).mpr ⟨?_, ?_⟩) hvf
  · filter_upwards [hvf] with y hy
    exact ((Lp.memLp (v y)).integrable (by norm_num)).congr hy

  · refine (hv.norm.mul_const (μ Set.univ ^ (2⁻¹ : ℝ)).toReal).mono'
      (hf.norm.integral_prod_right') ?_
    filter_upwards [hvf] with y hy
    change ‖∫ x, ‖f y x‖ ∂μ‖ ≤ _
    rw [← integral_congr_ae (show (fun x => ‖v y x‖) =ᵐ[μ] fun x => ‖f y x‖ from
        hy.mono (fun x => congrArg _)), Real.norm_of_nonneg (by positivity)]
    exact integral_norm_L2_le _

end OAI.MeasureTheory.Langlands
