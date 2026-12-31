module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! L¹-translation continuity, for raw functions. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology

namespace OAI.Analysis.Langlands

variable {X G E : Type*} [TopologicalSpace X] [MeasurableSpace G] {μ : Measure G}
  [NormedAddCommGroup E]

theorem dist_toL1 {f g : G → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    dist (hf.toL1 f) (hg.toL1 g) = ∫ x, ‖f x - g x‖ ∂μ := by
  change _ = ∫ x, ‖(f - g) x‖ ∂μ
  rw [dist_eq_norm, ← Integrable.toL1_sub,
    Integrable.norm_toL1_eq_lintegral_enorm,
    integral_norm_eq_lintegral_enorm (hf.sub hg).aestronglyMeasurable]

variable [TopologicalSpace G] [BorelSpace G]
  [InnerRegularCompactLTTop μ] [IsLocallyFiniteMeasure μ]

theorem continuous_toL1_comp [R1Space G] {f : X → G → E}
    (hf : ∀ z, Integrable (f z) μ)
    (hc : Continuous fun z ↦ (hf z).toL1 (f z))
    {T : X → G → G} (hT : Continuous (Function.uncurry T))
    (hp : ∀ z, MeasurePreserving (T z) μ μ) :
    Continuous fun z ↦ ((hp z).integrable_comp_of_integrable (hf z)).toL1 _ := by
  let t (z) : C(G, G) := ⟨T z, hT.comp (continuous_const.prodMk continuous_id)⟩
  have h := hc.compMeasurePreservingLp
    (ContinuousMap.continuous_of_continuous_uncurry t hT) hp (by simp)
  refine h.congr fun z ↦ Lp.ext ?_
  exact ((Lp.coeFn_compMeasurePreserving ..).trans
    ((hf z).coeFn_toL1.comp_tendsto (hp z).quasiMeasurePreserving.tendsto_ae)).trans
      (Integrable.coeFn_toL1 _).symm

theorem tendsto_integral_norm_sub_comp [R1Space G] {f : G → E} (hf : Integrable f μ)
    {T : X → G → G} (hT : Continuous (Function.uncurry T))
    (hp : ∀ z, MeasurePreserving (T z) μ μ) (b : X) :
    Tendsto (fun z ↦ ∫ x, ‖f (T z x) - f (T b x)‖ ∂μ) (𝓝 b) (𝓝 0) := by
  have h := continuous_toL1_comp (fun _ ↦ hf) continuous_const hT hp
  have := tendsto_iff_dist_tendsto_zero.mp (h.tendsto b)
  simp only [dist_toL1] at this
  exact this

variable [Group G] [IsTopologicalGroup G]

theorem tendsto_integral_norm_sub_mul_left [IsMulLeftInvariant μ] {f : G → E}
    (hf : Integrable f μ) (b : G) :
    Tendsto (fun z ↦ ∫ x, ‖f (z * x) - f (b * x)‖ ∂μ) (𝓝 b) (𝓝 0) :=
  tendsto_integral_norm_sub_comp hf continuous_mul (measurePreserving_mul_left μ) b

theorem tendsto_integral_norm_sub_mul_right [IsMulRightInvariant μ] {f : G → E}
    (hf : Integrable f μ) (b : G) :
    Tendsto (fun z ↦ ∫ x, ‖f (x * z) - f (x * b)‖ ∂μ) (𝓝 b) (𝓝 0) :=
  tendsto_integral_norm_sub_comp hf (continuous_snd.mul continuous_fst)
    (measurePreserving_mul_right μ) b

end OAI.Analysis.Langlands
