module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Summability from a counting bound
-/

public section
noncomputable section

namespace OAI.Analysis.Langlands

theorem summable_rpow_of_count {ι : Type*} {w h : ι → ℝ} {a b C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, 1 ≤ h i) (ha : 0 ≤ a) (hb : b < a) (hC : 0 ≤ C)
    (count : ∀ R : ℝ, 1 ≤ R → ∀ S : Finset ι, (∀ i ∈ S, h i ≤ R) →
      ∑ i ∈ S, w i ≤ C * R ^ b) :
    Summable fun i ↦ w i * h i ^ (-a) := by
  choose n hl hu using fun i ↦ exists_nat_pow_near (hh i) one_lt_two
  let g (k : ℕ) := C * 2 ^ b * (2 ^ (b + -a)) ^ k
  have hg : Summable g := (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (show b + -a < 0 by linarith))).mul_left _
  refine summable_of_sum_le
    (fun i ↦ mul_nonneg (hw i) (Real.rpow_nonneg (zero_le_one.trans (hh i)) _))
    (c := ∑' k, g k) fun S ↦ ?_
  have hm : ∀ i ∈ S, n i ∈ S.image n := fun _ hi ↦ Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine le_trans (Finset.sum_le_sum (fun k _ ↦ ?_))
    (hg.sum_le_tsum _ (fun _ _ ↦ by dsimp [g]; positivity))
  calc
    _ ≤ ∑ i ∈ S with n i = k, w i * ((2 : ℝ)^k)^(-a) := by
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
      rw [← (Finset.mem_filter.mp hi).2]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (hl i) (by linarith)
    _ ≤ (C * (2^(k+1))^b) * (2^k)^(-a) := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right
        (count _ (one_le_pow₀ one_le_two) _ (fun i hi ↦ ?_)) (by positivity)
      rw [← (Finset.mem_filter.mp hi).2]
      exact (hu i).le
    _ = g k := by
      unfold g
      rw [pow_succ, Real.mul_rpow (by positivity) zero_le_two,
        ← Real.rpow_mul_natCast zero_le_two, mul_comm (b + -a), Real.rpow_natCast_mul zero_le_two,
        Real.rpow_add (by positivity)]
      ring

end OAI.Analysis.Langlands
