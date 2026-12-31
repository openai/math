module

public import OAI.NumberTheory.Langlands.Horizon
public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.PNT.Vague
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scalar horizon from PNT
-/

public section

open Filter MeasureTheory Multiplicative
open scoped Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands Langlands

open Langlands.TimeGroup

variable [PNT.PrimeTheorem]

lemma tendsto_deltaPrime_vague {f : ℝ → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun y ↦ ∑' p, deltaPrime p * f (logPrime p-y)) atTop (𝓝 (∫ x, f x)) := by
  simpa only [mul_one, deltaPrime, logPrime, PNT.primes_L, PNT.primes_q] using
    PNT.PrimeTheorem.asymptotic.vague_nonneg (fun _ ↦ zero_le_one) hf hc

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma horizonLaw_haarProb : HorizonLaw (fun _ ↦ haarProb G) := by
  intro f hf hc
  rw [kappa, integral_prod _ (hf.integrable_of_hasCompactSupport hc)]
  apply tendsto_deltaPrime_vague (f := fun x ↦ ∫ g, f (ofAdd x, g) ∂haarProb G)
  · simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (f := fun x g ↦ f (ofAdd x, g)) (μ := haarProb G)
      (hf.comp (continuous_fst.ofAdd.prodMk continuous_snd)) isCompact_univ
  · obtain ⟨C,hC⟩ := exists_time_bound hc
    refine HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-C) C)
      isCompact_Icc (fun x hx ↦ abs_le.mp ?_)
    by_contra h
    have : ∀ g, f (ofAdd x, g) = 0 := fun g ↦ by_contra fun hh ↦ h (hC _ hh)
    exact hx (by simp [this])

end OAI.NumberTheory.Langlands.ArithmeticIntersections
