module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PlaceLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Cheb.Interval

/-!
# Prime distribution in multiplicative intervals

Auxiliary arithmetic inputs, proved before location using the signed Weil formula
(always with probability Haar). In each theorem one can omit a fixed finite set of
primes, and we can match a chosen Frobenius element (not just conjugacy class)
since the sum runs over places with weight equal to local degree over global
degree.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Filter Set
open scoped Topology

variable {K : Type} [Field K] [NumberField K] [Places K] [IsGalois ℚ K]

theorem finite_place_log_le (K : Type) [Field K] [NumberField K] [Places K] (b : ℝ) :
    {v : FPlace K | Real.log v.p ≤ b}.Finite := by
  exact Cheb.finite_place_log_le K b

theorem chebotarev_log {S : Set Nat.Primes} (hS : S ∈ cofinite)
    (g : Gal(K/ℚ)) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun t : ℝ => ∑' v : FPlace K,
      {v : FPlace K | v.p ∈ S ∧ v.frobOver ℚ = g ∧ Real.log v.p - t ∈ Ico a b}.indicator
        (fun v => (v.localDegree / (Module.finrank ℚ K : ℝ)) * Real.log v.p / v.p) v)
      atTop (𝓝 ((b - a) / Module.finrank ℚ K)) := by
  exact Cheb.chebotarev_log hS g hab

theorem chebotarev_mul {S : Set Nat.Primes} (hS : S ∈ cofinite)
    (g : Gal(K/ℚ)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x : ℝ => (∑' v : FPlace K,
      {v : FPlace K | v.p ∈ S ∧ v.frobOver ℚ = g ∧ (v.p : ℝ) ∈ Ioo (a*x) (b*x)}.indicator
        (fun v => (v.localDegree / (Module.finrank ℚ K : ℝ)) * Real.log v.p) v) / x)
      atTop (𝓝 ((b - a) / Module.finrank ℚ K)) := by
  exact Cheb.chebotarev_mul hS g ha hab

theorem frequently_frobOver_eq (g : Gal(K/ℚ)) :
    ∃ᶠ v : FPlace K in cofinite, v.frobOver ℚ = g := by
  exact Cheb.frequently_frobOver_eq g

theorem frequently_localDegree_one (K : Type) [Field K] [NumberField K]
    [Places K] [IsGalois ℚ K] :
    ∃ᶠ v : FPlace K in cofinite, v.localDegree = 1 := by
  exact Cheb.frequently_localDegree_one K

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
