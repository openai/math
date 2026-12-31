module

public import OAI.NumberTheory.Langlands.FrobLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.RealizationAggregate
public import OAI.NumberTheory.Langlands.PNT.Diff
public import OAI.NumberTheory.Langlands.PlacesContactSum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinComparison.ArtinAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.AggregateArch
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
import OAI.NumberTheory.Langlands.FinPlace.Indices

/-!
# Total contact equals log root discriminant

Finishing step for `AggregateTheory` and for compensation via primes.
Uses local different and p-different laws.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Real _root_.NumberField PNT
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [PDiffLaws] [LocalContactSum]

lemma sum_contact_eq_pDiff (v : FinPlace K) :
    ∑ g, v.contact g = pDiff K v.p * log v.p.val := by
  simp only [FinPlace.contact_eq, ← Finset.mul_sum, FinPlace.sum_inertiaNum]
  rw [pDiff_eq, absRamIndex_eq _ v.p.val, FinPlace.ramIndex_padic_comp]
  exact mul_comm _ _

variable {s : Finset Nat.Primes}

omit [IsGalois ℚ K] [LocalContactSum] in
lemma log_root_eq_sum (hs : ramPrimes K ⊆ s) :
    log (rootDiscr K) = ∑ p ∈ s, pDiff K p * log p.val := by
  rw [← logRD_eq_sum]
  · have : 0 < |(discr K : ℝ)| := by
      exact_mod_cast abs_pos.mpr (discr_ne_zero K)
    rw [rootDiscr_def, Int.cast_abs, Real.log_rpow this, mul_comm, ← div_eq_mul_inv]
    rfl
  intro v hv w hw
  exact (notMem_ramPrimes K v.p).mp (mt (@hs _) hv) w (by rw [← hw, w.p_restrict])

/- Sum a finite-place contribution over rational primes.
This normalization change also suits other instances of aggregate payment. -/
omit [PDiffLaws] [LocalContactSum] [IsGalois ℚ K] in
lemma sum_via_primes (f : FinPlace K → ℝ) (hs : ∀ v, v.p ∉ s → f v = 0) :
    HasSum f (∑ p ∈ s, ∑ v ∈ FinPlace.placesOver K p, f v) := by
  rw [← Finset.sum_biUnion]
  · refine hasSum_sum_of_ne_finset_zero (fun v hv => hs v fun hm => hv ?_)
    exact Finset.mem_biUnion.mpr ⟨v.p, hm, (v.mem_placesOver _).mpr rfl⟩
  · exact fun i _ j _ h => Finset.disjoint_left.mpr fun v a b =>
      h (((v.mem_placesOver _).mp a).symm.trans ((v.mem_placesOver _).mp b))

lemma contact_total (hs : ramPrimes K ⊆ s) :
    HasSum (fun v : FinPlace K => v.toPlace.weight * ∑ g, v.contact g)
      (Real.log (NumberField.rootDiscr K)) := by
  simp_rw [sum_contact_eq_pDiff]
  convert sum_via_primes (s := s) _ _ using 1
  · rw [log_root_eq_sum hs]
    refine Finset.sum_congr rfl fun p _ => ?_
    nth_rw 1 [← one_mul (pDiff K p * _), ← FinPlace.sum_weight_placesOver K p,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [(v.mem_placesOver _).mp hv]
  · intro v hv
    have := log_root_eq_sum (hs.trans (Finset.subset_insert v.p s))
    rw [log_root_eq_sum hs, Finset.sum_insert hv] at this
    rw [(add_eq_right.mp this.symm), mul_zero]

lemma aggregate_from [ArtinComparison] (hr : (ramPrimes K).Finite) : Aggregate K :=
  aggregate_of ArtinComparison.spec (contact_total (s := hr.toFinset) (by simp))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
