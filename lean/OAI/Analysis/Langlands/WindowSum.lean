module

public import Mathlib.Analysis.PSeries

/-!
# Summing with logarithmic window counts

Weights with mass locally bounded by a constant times log have a bounded
weighted sum against any power-decay of exponent strictly greater than one.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands

open Real Finset

/-- An absolute constant depending on the exponent only. -/
def windowFactor (a : ℝ) : ℝ :=
  ∑' n : ℤ, log (2 + |(n : ℝ)|) * (1 + |(n : ℝ)|) ^ (-a)

lemma windowFactor_nonneg (a : ℝ) : 0 ≤ windowFactor a :=
  tsum_nonneg fun n ↦ mul_nonneg (log_nonneg (by linarith [abs_nonneg (n : ℝ)])) (by positivity)

lemma hasSum_windowFactor {a : ℝ} (ha : 1 < a) :
    HasSum (fun n : ℤ ↦ log (2 + |(n : ℝ)|) * (1 + |(n : ℝ)|) ^ (-a)) (windowFactor a) := by
  apply Summable.hasSum
  obtain ⟨b, hb, hba⟩ := exists_between ha
  have he : 0 < a - b := sub_pos.mpr hba
  apply ((summable_abs_int_rpow hb).mul_left
    ((2 : ℝ) ^ (a - b) / (a - b))).of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  set x := |(n : ℝ)|
  have hx : 0 < x := abs_pos.mpr (by exact_mod_cast hn)
  have hl : 0 ≤ log (2 + x) := log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg hl (by positivity))]
  calc
    _ ≤ (2 + x) ^ (a - b) / (a - b) * (1 + x) ^ (-a) := by
      gcongr
      exact log_le_rpow_div (by positivity) he
    _ ≤ (2 * (1 + x)) ^ (a - b) / (a - b) * (1 + x) ^ (-a) := by
      gcongr
      linarith
    _ = 2 ^ (a - b) / (a - b) * (1 + x) ^ (-b) := by
      rw [mul_rpow (by positivity) (by positivity),
        show -b = a - b + -a by ring, rpow_add (by positivity : 0 < 1 + x)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)) (by positivity)

private lemma exists_window (x : ℝ) : ∃ n : ℤ, |x - n| ≤ 1 ∧ |(n : ℝ)| ≤ |x| := by
  rcases le_total 0 x with hx|hx
  · have : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
    refine ⟨⌊x⌋, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
    · rw [abs_of_nonneg hx, abs_of_nonneg (by positivity)]
      exact Int.floor_le x
  · have : ⌈x⌉ ≤ 0 := Int.ceil_nonpos.mpr hx
    refine ⟨⌈x⌉, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith [Int.le_ceil x, Int.ceil_lt_add_one x]
    · rw [abs_of_nonpos hx, abs_of_nonpos (by exact_mod_cast this)]
      exact neg_le_neg (Int.le_ceil x)

variable {ι : Type*} {w t : ι → ℝ} {a C : ℝ}
  (ha : 1 < a) (hw : ∀ i, 0 ≤ w i)
  (h : ∀ T : ℝ, ∀ s : Finset ι, (∀ i ∈ s, |t i - T| ≤ 1) →
    ∑ i ∈ s, w i ≤ C * log (2 + |T|))

include ha hw h

lemma sum_le_windowFactor (s : Finset ι) :
    ∑ i ∈ s, w i * (1 + |t i|) ^ (-a) ≤ C * windowFactor a := by
  choose g h₁ h₂ using fun i ↦ exists_window (t i)
  rw [← sum_fiberwise_of_maps_to (t := s.image g) (g := g) (fun _ hi ↦ mem_image_of_mem _ hi)]
  have h0 (T : ℝ) : 0 ≤ C * log (2 + |T|) := by simpa using h T ∅ (by simp)
  apply le_trans _ (sum_le_hasSum (s.image g)
    (fun i _ ↦ by rw [← mul_assoc]; exact mul_nonneg (h0 _) (by positivity))
    ((hasSum_windowFactor ha).mul_left C))
  refine sum_le_sum fun n _ ↦ ?_
  rw [← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (h n ({i ∈ s | g i = n}) (fun i hi ↦ by rw [← (mem_filter.mp hi).2]; exact h₁ i))
    (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
  rw [← (mem_filter.mp hi).2]
  exact rpow_le_rpow_of_nonpos (by positivity) (by linarith [h₂ i]) (by linarith)

lemma summable_of_window :
    Summable (fun i ↦ w i * (1 + |t i|) ^ (-a)) :=
  summable_of_sum_le (fun i ↦ mul_nonneg (hw i) (by positivity))
    (sum_le_windowFactor ha hw h)

lemma tsum_le_windowFactor :
    ∑' i, w i * (1 + |t i|) ^ (-a) ≤ C * windowFactor a :=
  le_of_tendsto' (summable_of_window ha hw h).hasSum (sum_le_windowFactor ha hw h)

end OAI.Analysis.Langlands
