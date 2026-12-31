module

public import OAI.LieTheory.Langlands.Conv
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Approximation in smooth norms
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open Analysis.Langlands Langlands NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open _root_.MeasureTheory Set

variable [IsMatrixLie G]
variable {f : G → E} {ε : ℝ} {d : ℕ}

omit [NormedSpace ℝ E] in
lemma eventually_translate (hf : Continuous f) (hs : HasCompactSupport f)
    (he : 0 < ε) :
    ∀ᶠ a in 𝓝 (1 : G), ∀ g, ‖f (a⁻¹ * g) - f g‖ ≤ ε := by
  let := IsTopologicalGroup.rightUniformSpace G
  have hu := hs.uniformContinuous_of_continuous hf
  have hevent : ∀ᶠ p : G × G in uniformity G, dist (f p.1) (f p.2) < ε :=
    hu.eventually (Metric.dist_mem_uniformity he)
  have : IsRightUniformGroup G := ⟨rfl⟩
  rw [IsRightUniformGroup.uniformity_eq] at hevent
  obtain ⟨s, hs, hb⟩ := hevent
  filter_upwards [hs] with a ha g
  rw [← dist_eq_norm_sub]
  exact le_of_lt (@hb (a⁻¹ * g, g)
    (show g * (a⁻¹ * g)⁻¹ ∈ s by simpa using ha))

lemma eventually_leftJet_translate (hf : IsC d f) (hs : HasCompactSupport f)
    (he : 0 < ε) :
    ∀ᶠ a in 𝓝 (1 : G), ∀ i ∈ Iic d, ∀ g,
      ‖leftJet i f (a⁻¹ * g) - leftJet i f g‖ ≤ ε :=
  (eventually_all_finite (finite_Iic d)).mpr fun i hi =>
    eventually_translate (hf.continuous_leftJet (by exact_mod_cast mem_Iic.mp hi))
      (hs.leftJet i) he

lemma eventually_smoothNorm_translate (hf : IsC d f) (hs : HasCompactSupport f)
    (he : 0 < ε) :
    ∀ᶠ a in 𝓝 (1 : G), smoothNorm d (fun g => f (a⁻¹ * g) - f g) ≤ ε := by
  filter_upwards [eventually_leftJet_translate hf hs he] with a ha
  refine smoothNorm_le fun i hi g => ?_
  have h := hf.of_nat_le hi
  rw [leftJet_sub (h.comp_mul_left _) h, leftJet_comp_mul_left]
  exact ha i hi g

variable [MeasurableSpace G] [BorelSpace G]

lemma exists_smoothNorm_measConv_sub_le [CompleteSpace E]
    (hf : IsC d f) (hs : HasCompactSupport f) (he : 0 < ε) :
    ∃ s ∈ 𝓝 (1 : G), ∀ μ : Measure G, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, a ∈ s) →
      smoothNorm d (fun g => measConv μ f g - f g) ≤ ε := by
  refine ⟨_, eventually_leftJet_translate hf hs he, fun μ hμ ha =>
    smoothNorm_le fun i hi g => ?_⟩
  rw [leftJet_sub ((hf.measConv hs (by simp)).of_nat_le hi) (hf.of_nat_le hi)]
  have h := dominatedLeftJets_measConv (μ := μ) hf hs
  have hi' : (i : WithTop ℕ∞) ≤ d := by exact_mod_cast hi
  change ‖leftJet i (fun g => ∫ a, f (a⁻¹ * g) ∂μ) g - _‖ ≤ _
  rw [h.leftJet_integral hi',
    show leftJet i f g = ∫ _ : G, leftJet i f g ∂μ by simp,
    ← integral_sub (h.integrable_jet hi' g) (integrable_const _)]
  refine (norm_integral_le_of_norm_le_const (C := ε) ?_).trans (by simp)
  filter_upwards [ha] with a ha
  rw [leftJet_comp_mul_left]
  exact ha i hi g

end OAI.LieTheory.Langlands
