module

public import OAI.Analysis.Langlands.Corr
import OAI.Analysis.Langlands.Conv
import OAI.Analysis.Langlands.ConvCont

/-!
# Correlations as convolutions
-/

public section

namespace OAI.Analysis.Langlands

open MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate

variable {G 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {μ : Measure G} [IsInvInvariant μ] {f g : G → 𝕜}

lemma IsSignal.conj_inv (hf : IsSignal f) : IsSignal (fun x => conj (f x⁻¹)) :=
  (hf.map RCLike.continuous_conj (map_zero _)).comp_homeomorph (.inv _)

lemma IsSignal.continuous_mulCorr [IsMulLeftInvariant μ] [IsLocallyFiniteMeasure μ]
    [InnerRegularCompactLTTop μ] (hf : IsSignal f) (hg : IsSignal g) :
    Continuous (mulCorr μ f g) := by
  rw [mulCorr_eq_mulConv]
  exact hf.conj_inv.continuous_mulConv hg

variable [MeasurableMul₂ G] [IsFiniteMeasureOnCompacts μ] [SFinite μ]

lemma IsSignal.mulCorr (hf : IsSignal f) (hg : IsSignal g) : IsSignal (mulCorr μ f g) := by
  rw [mulCorr_eq_mulConv]
  exact hf.conj_inv.mulConv hg

lemma integral_mulCorr_self [IsMulLeftInvariant μ] (hf : IsSignal f) (hg : IsSignal g) :
    ∫ x, mulCorr μ f g x ∂μ = conj (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  rw [mulCorr_eq_mulConv, integral_mulConv hf.conj_inv hg, integral_conj, integral_inv_eq_self]

end OAI.Analysis.Langlands
