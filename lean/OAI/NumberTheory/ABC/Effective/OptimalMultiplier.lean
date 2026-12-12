module

public import OAI.NumberTheory.ABC.Effective.Statement
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.NumberTheory.ABC.Rational.ProbesGrouping

public section

namespace OAI.NumberTheory.ABC.Effective

open Real
open OAI.NumberTheory.ABC.Rational.Probes (radical_pos)

variable {δ : ℝ} {t : RawTriple}

lemma Admissible.c_pos (ht : Admissible t) : 0 < t.2.2 :=
  ht.2.2.1 ▸ add_pos ht.1 ht.2.1

private lemma rad_pos (n : ℕ) : 0 < (radical n : ℝ) :=
  Nat.cast_pos.mpr (radical_pos _)

private lemma denom_pos (n : ℕ) (δ : ℝ) :
    0 < (radical n : ℝ) ^ (1 + δ) :=
  rpow_pos_of_pos (rad_pos _) _

lemma ratio_pos (δ : ℝ) (ht : Admissible t) : 0 < ratio δ t :=
  div_pos (Nat.cast_pos.mpr ht.c_pos) (denom_pos _ _)

private lemma ratio_le_iff {C : ℝ} :
    ratio δ t ≤ C ↔ (t.2.2 : ℝ) ≤ C * (radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + δ) :=
  div_le_iff₀ (denom_pos _ _)

/-! ## A finite, attained optimum below the threshold -/

lemma mem_candidates {n : ℕ} :
    t ∈ candidates n ↔ Admissible t ∧ t.2.2 < n := by
  simp only [candidates, List.mem_filter, List.mem_flatMap, List.mem_range,
    List.mem_map, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hab := h.1.2.2.1
  exact ⟨t.1, by omega, t.2.1, by omega, by rw [hab]⟩

lemma mem_candidates_cutoff : t ∈ candidates (cutoff δ) ↔ t ∈ cut δ :=
  mem_candidates

lemma finite_cut (δ : ℝ) : (cut δ).Finite :=
  (candidates (cutoff δ)).finite_toSet.subset (fun _ => mem_candidates_cutoff.mpr)

private lemma two_lt_cutoff (δ : ℝ) : 2 < cutoff δ :=
  Nat.le_pow (show 0 < heightThreshold (eta δ) from pow_pos (by decide) _)

/-- The cutoff set contains (1, 1, 2). -/
lemma seed_mem (δ : ℝ) : (1, 1, 2) ∈ cut δ :=
  ⟨by decide, two_lt_cutoff δ⟩

/-- The supremum is attained. -/
theorem isGreatest_optimum (δ : ℝ) : IsGreatest (ratio δ '' cut δ) (optimum δ) := by
  have hne : (cut δ).Nonempty := ⟨_, seed_mem _⟩
  have hf := (finite_cut δ).image (ratio δ)
  exact ⟨(hne.image _).csSup_mem hf, fun _ => le_csSup hf.bddAbove⟩

lemma ratio_le_optimum (ht : t ∈ cut δ) : ratio δ t ≤ optimum δ :=
  (isGreatest_optimum δ).2 (Set.mem_image_of_mem _ ht)

lemma optimum_pos (δ : ℝ) : 0 < optimum δ :=
  (ratio_pos δ (seed_mem δ).1).trans_le (ratio_le_optimum (seed_mem δ))

lemma optimum_lt_cutoff (hδ : 0 < δ) : optimum δ < (cutoff δ : ℝ) := by
  obtain ⟨t, ht, e⟩ := (isGreatest_optimum δ).1
  calc
    optimum δ = ratio δ t := e.symm
    _ ≤ (t.2.2 : ℝ) := div_le_self (Nat.cast_nonneg _)
      (one_le_rpow (Nat.one_le_cast.mpr (radical_pos _)) (by positivity))
    _ < _ := Nat.cast_lt.mpr ht.2

/-! ## Strict comparison from the logarithmic bound -/

lemma ratio_seed (δ : ℝ) : ratio δ (1, 1, 2) = (2 : ℝ) ^ (-δ) := by
  simp only [ratio, one_mul, radical, Nat.prime_two.primeFactors,
    Finset.prod_singleton, id_eq, Nat.cast_ofNat]
  simpa using (rpow_sub (show (0 : ℝ) < 2 by norm_num) 1 (1 + δ)).symm

private lemma log_ratio (δ : ℝ) (ht : Admissible t) :
    log (ratio δ t) =
    log t.2.2 - (1 + δ) * log (radical (t.1 * t.2.1 * t.2.2)) := by
  rw [ratio, log_div (Nat.cast_pos.mpr ht.c_pos).ne' (denom_pos _ _).ne',
    log_rpow (rad_pos _)]

private lemma height_ge {c : ℕ} (h : cutoff δ ≤ c) :
    (heightThreshold (eta δ) : ℝ) ≤ log c := by
  have h3 : (1 : ℝ) ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr exp_one_lt_three.le
  have hN : 0 < (cutoff δ : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (two_lt_cutoff δ))
  refine le_trans ?_ (log_le_log hN (Nat.cast_le.mpr h))
  rw [cutoff, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h3

private lemma log_two_lt {η : ℝ} (hη : 0 < η) :
    log 2 < (heightThreshold η : ℝ) * η := by
  have hexp : ⌈64000 / η⌉₊ ≤ heightThreshold η := calc
    _ ≤ wittLength η := Nat.lt_two_pow_self.le
    _ ≤ (wittLength η) ^ 50 := Nat.le_pow (by decide)
    _ ≤ digitCount η := Nat.lt_two_pow_self.le
    _ ≤ (digitCount η) ^ 3 := Nat.le_pow (by decide)
    _ ≤ heightThreshold η := Nat.lt_two_pow_self.le
  calc
    log 2 < 64000 := (log_le_sub_one_of_pos (by norm_num)).trans_lt (by norm_num)
    _ ≤ _ := (div_le_iff₀ hη).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hexp))

private lemma discount (hδ : 0 < δ) (H : ℝ) :
    H - (1 + δ) * ((1 - eta δ) * H) = -δ * (H * eta δ) := by
  unfold eta
  field_simp
  ring

/-- Strict comparison for triples at or above the cutoff, as in the paper's deduction
of Theorem A from Theorem B. -/
theorem ratio_lt_seed_of_cutoff_le (hB : LogRadicalBound) (hδ : 0 < δ)
    (ht : Admissible t) (h : cutoff δ ≤ t.2.2) :
    ratio δ t < ratio δ (1, 1, 2) := by
  have hη : 0 < eta δ := div_pos hδ (by positivity)
  have half : eta δ < 1 / 2 := by
    rw [eta, div_lt_iff₀ (by positivity)]
    linarith only
  have hR := hB _ hη half _ _ _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 (height_ge h)
  apply (log_lt_log_iff (ratio_pos _ ht) (ratio_pos _ (seed_mem δ).1)).mp
  rw [log_ratio _ ht, ratio_seed, log_rpow (by norm_num)]
  calc
    _ < log t.2.2 - (1 + δ) * ((1 - eta δ) * log t.2.2) :=
      sub_lt_sub_left (mul_lt_mul_of_pos_left hR (by positivity)) _
    _ = -δ * (log t.2.2 * eta δ) := discount hδ _
    _ < -δ * log 2 := mul_lt_mul_of_neg_left
      ((log_two_lt hη).trans_le (mul_le_mul_of_nonneg_right (height_ge h) hη.le))
      (neg_neg_of_pos hδ)

/-! ## The least multiplier and the bound -/

lemma ratio_lt_optimum (hB : LogRadicalBound) (hδ : 0 < δ)
    (ht : Admissible t) (h : cutoff δ ≤ t.2.2) :
    ratio δ t < optimum δ :=
  (ratio_lt_seed_of_cutoff_le hB hδ ht h).trans_le (ratio_le_optimum (seed_mem δ))

lemma ratio_le_optimum_of_admissible (hB : LogRadicalBound) (hδ : 0 < δ) (ht : Admissible t) :
    ratio δ t ≤ optimum δ := by
  rcases lt_or_ge t.2.2 (cutoff δ) with h | h
  · exact ratio_le_optimum ⟨ht, h⟩
  · exact (ratio_lt_optimum hB hδ ht h).le

/-- The finite optimum is the least multiplier. -/
theorem isLeast_optimum (hB : LogRadicalBound) (hδ : 0 < δ) :
    IsLeast (multipliers δ) (optimum δ) := by
  constructor
  · exact fun _ _ _ ht => ratio_le_iff.mp (ratio_le_optimum_of_admissible hB hδ ht)
  · intro C hC
    obtain ⟨⟨a, b, c⟩, ht, e⟩ := (isGreatest_optimum δ).1
    rw [← e]
    exact ratio_le_iff.mpr (hC a b c ht.1)

/-- The cutoff is itself a valid multiplier. -/
theorem cutoff_mem_multipliers (hB : LogRadicalBound) (hδ : 0 < δ) :
    (cutoff δ : ℝ) ∈ multipliers δ :=
  fun _ _ _ ht => ratio_le_iff.mp
    ((ratio_le_optimum_of_admissible hB hδ ht).trans (optimum_lt_cutoff hδ).le)

end OAI.NumberTheory.ABC.Effective
