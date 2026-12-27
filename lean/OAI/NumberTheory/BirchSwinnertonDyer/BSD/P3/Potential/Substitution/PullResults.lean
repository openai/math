module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.PullMass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Counting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P3.Potential
open Germ TopologicalSpace MeasureTheory Filter Real Set Metric
open scoped Topology ENNReal

variable {U : Opens ℂ} {g : ℂ → ℂ} {D E : Disk} {a : ℂ}


namespace Substitution
variable (hg : Substitution U g)
include hg

theorem integrable (hD : D.set ⊆ U) {μ : Mass} (h : μ.FiniteOn univ) :
    Integrable (countZeros g D) μ.pos ∧ Integrable (countZeros g D) μ.neg :=
  ⟨hg.integrable_count hD (h.pos (hg.image_compact hD) (subset_univ _)),
    hg.integrable_count hD (h.neg (hg.image_compact hD) (subset_univ _))⟩

theorem integral_injOn (hD : D.set ⊆ U) (hi : InjOn g U) (μ : Mass) :
    μ.integral (countZeros g D) = μ.eval (g '' D.set) := by
  rw [hg.countZeros_injOn hD hi]
  simp [Mass.integral, integral_indicator (hg.image_compact hD).measurableSet, Mass.eval]


omit hg in
private lemma nMass_sum {ι : Type*} (μ : ι → Measure ℂ) :
    nMass g (Measure.sum μ) D = ∑' i, nMass g (μ i) D :=
  lintegral_sum_measure _ μ

theorem integral_sum (hD : D.set ⊆ U) (μ : ℤ → Measure ℂ)
    (hm : ∀ K : Set ℂ, IsCompact K → (∑' i, μ i K) < ∞) :
    (∑' i, nMass g (μ i) D) < ∞ ∧
    (Mass.mk (Measure.sum fun i : {i : ℤ // Odd i} => μ i)
             (Measure.sum fun i : {i : ℤ // Even i} => μ i)).integral (countZeros g D) =
      ∑' i, (-1)^(i+1) * (nMass g (μ i) D).toReal := by
  have hf : (∑' i, nMass g (μ i) D) < ∞ := by
    rw [← nMass_sum]
    apply hg.nMass_fin hD
    rw [Measure.sum_apply _ (hg.image_compact hD).measurableSet]
    exact hm _ (hg.image_compact hD)
  refine ⟨hf, ?_⟩
  have hi := ENNReal.lt_top_of_tsum_ne_top hf.ne
  simp only [Mass.integral, hg.integral_count hD, nMass_sum]
  rw [Jensen.mix_eq_sub (ENNReal.summable_toReal hf.ne),
    ENNReal.tsum_toReal_eq (fun _ => (hi _).ne), ENNReal.tsum_toReal_eq (fun _ => (hi _).ne)]

end Substitution
end BSD.P3.Potential

end OAI.NumberTheory.BirchSwinnertonDyer
