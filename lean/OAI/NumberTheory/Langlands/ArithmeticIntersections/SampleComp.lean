module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
public import OAI.NumberTheory.Langlands.UDual.FourierComp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy

/-!
# Pullback of Fourier samples
-/

public section

open MeasureTheory Multiplicative
open scoped Matrix ComplexConjugate OAI.Analysis.Langlands.Frobenius

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands MeasureTheory.Langlands

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {F : TimeGroup G → ℂ}

private lemma integrable_modulate (hF : Integrable F (kappa G)) (t : ℝ) :
    Integrable (fun z => timeChar t z.1 * F z) (kappa G) :=
  hF.bdd_smul 1 ((map_continuous (timeChar t)).comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_timeChar _ _).le)

lemma integrable_time_angFT (hF : Integrable F (kappa G)) (t : ℝ) :
    Integrable (fun g => angFT (fun x => F (ofAdd x, g)) t) (haarProb G) :=
  (integrable_modulate hF t).integral_prod_right

set_option backward.isDefEq.respectTransparency.types false in
lemma sample_eq_fourier_angFT (hF : Integrable F (kappa G)) (ρ : UDual G) (t : ℝ) :
    sample F ρ t = ρ.fourier (fun g => angFT (fun x => F (ofAdd x, g)) t) := by
  have hi : Integrable (fun z => F z • TimeMode.ρ (ρ, t) z⁻¹) (volume.prod (haarProb G)) :=
    URep.integrable_fourier _ hF
  rw [sample_eq_integral hF, kappa, integral_prod_symm _ hi, UDual.fourier, URep.fourier]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  change _ = (∫ x, timeChar t x * F (x, g)) • ρ.ρ g⁻¹
  simp only [TimeMode.ρ_apply, Prod.fst_inv, Prod.snd_inv, timeChar_inv, neg_neg,
    ← integral_smul_const, mul_smul, smul_comm (timeChar t _)]

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H] {p : G →ₜ* H}
  (hp : Function.Surjective p) {f : TimeGroup H → ℂ}
include hp

lemma sample_comp {ρ : UDual G} {σ : UDual H} (hc : ∀ g, ρ.char g = σ.char (p g))
    (hf : Integrable f (kappa H)) (t : ℝ) :
    sample (fun z => f (map p z)) ρ t = ρ.pullMat σ p (sample f σ t) := by
  have hi : Integrable (fun z => f (map p z)) (kappa G) :=
    (kappa_preserving p hp).integrable_comp_of_integrable hf
  rw [sample_eq_fourier_angFT hi, sample_eq_fourier_angFT hf]
  exact UDual.fourier_comp hp hc (integrable_time_angFT hf t)

lemma sample_comp_eq_zero [T2Space H] {ρ : UDual G}
    (hc : ∀ σ : UDual H, ∃ X ≠ ρ, ∀ g, (X : UDual G).char g = σ.char (p g))
    (hf : Integrable f (kappa H)) (t : ℝ) :
    sample (fun z => f (map p z)) ρ t = 0 := by
  have hi : Integrable (fun z => f (map p z)) (kappa G) :=
    (kappa_preserving p hp).integrable_comp_of_integrable hf
  rw [sample_eq_fourier_angFT hi]
  exact UDual.fourier_comp_eq_zero hp hc (integrable_time_angFT hf t)

lemma spectralEnergy_comp [T2Space H] (M : UDual G → Measure ℝ) (N : UDual H → Measure ℝ)
    {j : UDual H → UDual G} (hj : Function.Injective j)
    (hc : ∀ σ g, (j σ).char g = σ.char (p g))
    (hm : ∀ σ, M (j σ) = N σ) (hf : Integrable f (kappa H)) :
    spectralEnergy M (fun z => f (map p z)) = spectralEnergy N f := by
  unfold spectralEnergy
  congr 1
  rw [← hj.tsum_eq]
  · refine tsum_congr fun σ => ?_
    simp only [hm, UDual.dim_eq_of_char_comp (hc σ), sample_comp hp (hc σ) hf, hsSq_eq_norm_sq,
      UDual.norm_pullMat hp (hc σ)]
  · intro ρ h
    by_contra hne
    have hz := sample_comp_eq_zero hp (ρ := ρ)
      (fun σ => ⟨j σ, fun e => hne ⟨σ, e⟩, hc σ⟩) hf
    apply h
    simp [hz, hsSq_eq_norm_sq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
