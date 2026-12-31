module

public import OAI.Analysis.SequenceSpaces.Lorentz.Definition
import Mathlib.Analysis.PSeries

/-!
# Bounds for Lorentz sequence size

The auxiliary cost uses averages of the decreasing rearrangement. We
use submajorization to make this subadditive, and Hardy's inequality
(squared, for sequences) to control it by strong and weak bounds.
-/

@[expose] public noncomputable section

namespace OAI.Analysis.SequenceSpaces.Lorentz

open scoped ENNReal
open Finset

variable {ι : Type*} {a b c : ι → ℝ} {n : ℕ} {x B δ : ℝ}

section Rearrangement

/-- Bounded nonnegative sequence. -/
structure Good (a : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  bdd : ∃ B : ℝ, ∀ i, a i ≤ B

def levels (a : ι → ℝ) (n : ℕ) : Set ℝ :=
  {t | t = 0 ∨ (0 ≤ t ∧ ∃ s : Finset ι, n < s.card ∧ ∀ i ∈ s, t ≤ a i)}

namespace Good

theorem levels_bdd (ha : Good a) : BddAbove (levels a n) := by
  obtain ⟨B, h⟩ := ha.bdd
  refine ⟨max 0 B, ?_⟩
  rintro t (rfl | ⟨_, s, hs, hs'⟩)
  · exact le_max_left _ _
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.zero_le n |>.trans_lt hs)
  exact (hs' i hi).trans ((h i).trans (le_max_right _ _))

theorem le_rank (ha : Good a) (hx : x ∈ levels a n) : x ≤ decreasingRearrangement a n :=
  le_csSup ha.levels_bdd hx

theorem rank_nonneg (ha : Good a) (n : ℕ) : 0 ≤ decreasingRearrangement a n :=
  ha.le_rank (.inl rfl)

theorem rank_antitone (ha : Good a) : Antitone (decreasingRearrangement a) := by
  intro m n hm
  apply csSup_le (s := levels a n) ⟨0, .inl rfl⟩
  rintro t (rfl | ⟨ht, s, hs, hs'⟩)
  · exact ha.rank_nonneg _
  exact ha.le_rank (.inr ⟨ht, s, hm.trans_lt hs, hs'⟩)

theorem rank_le_cesaroMean (ha : Good a) (n : ℕ) :
    decreasingRearrangement a n ≤ cesaroMean (decreasingRearrangement a) n := by
  rw [cesaroMean, le_div_iff₀ (by positivity), mul_comm]
  convert sum_le_sum (s := range (n + 1)) (fun i hi =>
    ha.rank_antitone (Nat.le_of_lt_succ (mem_range.mp hi))) using 1
  simp

section
variable {φ : ℝ → ℝ}

theorem sum_le_rank (ha : Good a) (hz : φ 0 = 0) (hm : MonotoneOn φ (Set.Ici 0))
    (s : Finset ι) (hs : s.card ≤ n) :
    ∑ i ∈ s, φ (a i) ≤ ∑ j ∈ range n, φ (decreasingRearrangement a j) := by
  classical
  induction n generalizing s with
  | zero =>
    have : s = ∅ := by simpa using hs
    simp [this]
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : s.card ≤ n
    · refine (ih s h).trans (le_add_of_nonneg_right ?_)
      rw [← hz]
      exact hm Set.self_mem_Ici (ha.rank_nonneg _) (ha.rank_nonneg _)
    replace h := lt_of_not_ge h
    obtain ⟨i, hi, hmin⟩ := exists_min_image s a (card_pos.mp (by omega))
    rw [← sum_erase_add _ _ hi]
    refine add_le_add (ih _ ?_) (hm (ha.nonneg _) (ha.rank_nonneg _) ?_)
    · rw [card_erase_of_mem hi]
      omega
    · exact ha.le_rank (.inr ⟨ha.nonneg _, s, h, hmin⟩)

/-- Conversely: an upper bound on sums over finite sets controls the rearrangement. -/
theorem rank_sum_le (ha : Good a) (hz : φ 0 = 0) (hm : MonotoneOn φ (Set.Ici 0))
    (hc : Continuous φ)
    (h : ∀ s : Finset ι, s.card ≤ n → ∑ i ∈ s, φ (a i) ≤ B) :
    ∑ j ∈ range n, φ (decreasingRearrangement a j) ≤ B := by
  classical
  induction n generalizing B with
  | zero => simpa using h ∅ (by simp)
  | succ n ih =>
    rw [sum_range_succ, ← le_sub_iff_add_le]
    apply ih
    intro s hs
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine closure_minimal (t := {x | φ x ≤ B - ∑ i ∈ s, φ (a i)}) ?_
      (isClosed_le hc continuous_const)
      (csSup_mem_closure ⟨0, .inl rfl⟩ ha.levels_bdd)
    rintro t (rfl | ⟨ht, u, hu, hu'⟩) <;> rw [Set.mem_ofPred_eq, le_sub_iff_add_le]
    · rw [hz, zero_add]
      exact h s (Nat.le_succ_of_le hs)
    obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (hs.trans_lt hu)
    calc
      _ ≤ φ (a i) + _ := by gcongr; exact hm ht (ha.nonneg _) (hu' i hi)
      _ ≤ B := by
        simpa only [sum_insert hi'] using h (insert i s)
          (by rw [card_insert_of_notMem hi']; omega)

end

theorem cesaroMean_add_le (ha : Good a) (hb : Good b) (hc : Good c) (h : ∀ i, a i ≤ b i + c i)
    (n : ℕ) :
    cesaroMean (decreasingRearrangement a) n ≤ cesaroMean
      (decreasingRearrangement b) n + cesaroMean (decreasingRearrangement c) n := by
  unfold cesaroMean
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply ha.rank_sum_le (φ := id) rfl monotoneOn_id continuous_id
  intro s hs
  calc
    _ ≤ ∑ i ∈ s, (b i + c i) := sum_le_sum fun i _ => h i
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (hb.sum_le_rank rfl monotoneOn_id s hs)
        (hc.sum_le_rank rfl monotoneOn_id s hs)

end Good
end Rearrangement

/-- Hardy's inequality by telescoping. -/
theorem hardy (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, cesaroMean f j ^ 2 ≤ 4 * ∑ j ∈ range n, f j ^ 2 := by
  let v := fun n => (∑ i ∈ range n, f i) / (n : ℝ)
  have hv (n : ℕ) : (n : ℝ) * v n = ∑ i ∈ range n, f i := by
    cases n with
    | zero => simp
    | succ n => exact mul_div_cancel₀ _ (by positivity)
  suffices (∑ j ∈ range n, cesaroMean f j ^ 2) + 2 * n * v n ^ 2 ≤
    4 * ∑ j ∈ range n, f j ^ 2 from
      (le_add_of_nonneg_right (by positivity)).trans this
  induction n with
  | zero => simp
  | succ n ih =>
    have recu := hv (n + 1)
    rw [sum_range_succ, ← hv n, Nat.cast_succ] at recu
    have : cesaroMean f n = v (n + 1) := by simp [cesaroMean, v]
    rw [sum_range_succ, sum_range_succ, this, Nat.cast_succ]
    linear_combination ih + sq_nonneg (2 * f n - v (n + 1))
      + 2 * (n : ℝ) * sq_nonneg (v n - v (n + 1)) + 4 * v (n + 1) * recu

/-- Nonnegative sequence with strong ℓ² norm bound. -/
structure HasStrongBound (a : ι → ℝ) (B : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  nn : 0 ≤ B
  sum_sq : ∀ s : Finset ι, ∑ i ∈ s, a i ^ 2 ≤ B ^ 2

namespace HasStrongBound

theorem bound (ha : HasStrongBound a B) (i : ι) : a i ≤ B := by
  exact le_of_sq_le_sq (by simpa using ha.sum_sq {i}) ha.nn

theorem good (ha : HasStrongBound a B) : Good a :=
  ⟨ha.nonneg, B, ha.bound⟩

theorem cesaroMean_nonneg (ha : HasStrongBound a B)
    (n : ℕ) : 0 ≤ cesaroMean (decreasingRearrangement a) n :=
  (ha.good.rank_nonneg _).trans (ha.good.rank_le_cesaroMean _)

theorem rank_sum_sq (ha : HasStrongBound a B) (n : ℕ) :
    ∑ j ∈ range n, decreasingRearrangement a j ^ 2 ≤ B ^ 2 :=
  ha.good.rank_sum_le (φ := (· ^ 2)) (by norm_num)
    (fun _ hx _ _ h => pow_le_pow_left₀ hx h _) (by fun_prop) (fun s _ => ha.sum_sq s)

theorem cesaroMean_sum_sq (ha : HasStrongBound a B) (n : ℕ) :
    ∑ j ∈ range n, cesaroMean (decreasingRearrangement a) j ^ 2 ≤ (2 * B) ^ 2 := by
  refine (hardy _ _).trans ?_
  rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (ha.rank_sum_sq _) (by norm_num)

theorem weak (ha : HasStrongBound a B) (n : ℕ) :
    √((n : ℝ) + 1) * decreasingRearrangement a n ≤ B := by
  refine le_of_sq_le_sq (le_trans ?_ (ha.rank_sum_sq (n + 1))) ha.nn
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  convert sum_le_sum (s := range (n + 1)) (fun i hi =>
    pow_le_pow_left₀ (ha.good.rank_nonneg _) (ha.good.rank_antitone
      (Nat.le_of_lt_succ (mem_range.mp hi))) 2) using 1
  simp

end HasStrongBound

theorem weak_avg {f : ℕ → ℝ} (hd : 0 ≤ δ)
    (h : ∀ n : ℕ, √((n : ℝ) + 1) * f n ≤ δ) (n : ℕ) :
    √((n : ℝ) + 1) * cesaroMean f n ≤ 2 * δ := by
  have hs (k : ℕ) : ∑ i ∈ range k, f i ≤ 2 * δ * √(k : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.cast_succ]
      apply le_of_mul_le_mul_left _ (show 0 < √((k : ℝ) + 1) by positivity)
      linear_combination √((k : ℝ) + 1) * ih + h k +
        δ * sq_nonneg (√((k : ℝ) + 1) - √(k : ℝ)) -
        δ * Real.sq_sqrt (show 0 ≤ (k : ℝ) + 1 by positivity) +
        δ * Real.sq_sqrt (show 0 ≤ (k : ℝ) by positivity)
  rw [cesaroMean, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hs (n + 1)) (Real.sqrt_nonneg _)).trans ?_
  rw [Nat.cast_succ, mul_left_comm, Real.mul_self_sqrt (by positivity)]

variable {h : ℝ≥0∞} {f g : ℕ → ℝ}

theorem weight_nonneg (h : ℝ≥0∞) (n : ℕ) : 0 ≤ weight h n := by unfold weight; positivity

theorem norm_weighted (hf : 0 ≤ f n) : ‖weighted h f n‖ = weight h n * f n :=
  Real.norm_of_nonneg (mul_nonneg (weight_nonneg ..) hf)

theorem size_nonneg (h : ℝ≥0∞) (f : ℕ → ℝ) : 0 ≤ size h f := by
  unfold size
  split
  · exact Real.iSup_nonneg fun _ => norm_nonneg _
  · exact Real.rpow_nonneg (tsum_nonneg (fun _ => by positivity)) _

theorem size_eq_norm (hpos : h ≠ 0) (hf : Memℓp (weighted h f) h) :
    size h f = ‖(⟨weighted h f, hf⟩ : lp (fun _ : ℕ => ℝ) h)‖ := by
  unfold size
  split
  next he => subst h; rw [lp.norm_eq_ciSup]
  next he =>
    rw [lp.norm_eq_tsum_rpow (ENNReal.toReal_pos hpos he), one_div]

theorem weight_top (n : ℕ) : weight ∞ n = √((n : ℝ) + 1) := by
  simp [weight, Real.sqrt_eq_rpow]

theorem norm_weighted_rpow (hp : h.toReal ≠ 0) (hf : 0 ≤ f n) :
    ‖weighted h f n‖ ^ h.toReal =
      (√((n : ℝ) + 1) * f n) ^ h.toReal / ((n : ℝ) + 1) := by
  rw [norm_weighted hf, weight, Real.rpow_sub (by positivity),
    ← Real.sqrt_eq_rpow, div_mul_eq_mul_div,
    Real.div_rpow (by positivity) (by positivity), Real.rpow_inv_rpow (by positivity) hp]

theorem norm_weighted_rpow_le (hh : 2 ≤ h.toReal) (hf : 0 ≤ f n)
    (hd : √((n : ℝ) + 1) * f n ≤ δ) :
    ‖weighted h f n‖ ^ h.toReal ≤ δ ^ (h.toReal - 2) * f n ^ 2 := by
  rw [norm_weighted_rpow (zero_lt_two.trans_le hh).ne' hf, div_le_iff₀ (by positivity)]
  conv_lhs => arg 2; rw [← sub_add_cancel h.toReal 2]
  rw [Real.rpow_add_of_nonneg (by positivity) (sub_nonneg.mpr hh) zero_le_two, Real.rpow_two,
    mul_pow, Real.sq_sqrt (by positivity), mul_comm _ (f n ^ 2), ← mul_assoc]
  gcongr

/-- Log-convexity between the endpoint norms. -/
theorem interp (hh : 2 ≤ h) (hB : 0 ≤ B) (hd : 0 ≤ δ) (hf : ∀ n, 0 ≤ f n)
    (hstrong : ∀ n, ∑ j ∈ range n, f j ^ 2 ≤ B ^ 2)
    (hweak : ∀ n : ℕ, √((n : ℝ) + 1) * f n ≤ δ) :
    Memℓp (weighted h f) h ∧ size h f ≤ δ ^ (1 - 2 / h.toReal) * B ^ (2 / h.toReal) := by
  by_cases ht : h = ∞
  · subst h
    have H (n : ℕ) : ‖weighted ∞ f n‖ ≤ δ := by
      rw [norm_weighted (hf n), weight_top]
      exact hweak n
    refine ⟨memℓp_infty ⟨δ, ?_⟩, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact H n
    · simpa [size] using ciSup_le H
  have h2 : 2 ≤ h.toReal := by simpa using ENNReal.toReal_mono ht hh
  have H (n : ℕ) : ∑ j ∈ range n, ‖weighted h f j‖ ^ h.toReal ≤ δ ^ (h.toReal - 2) * B ^ 2 := by
    refine le_trans (sum_le_sum fun j _ => norm_weighted_rpow_le h2 (hf j) (hweak j)) ?_
    rw [← mul_sum]
    gcongr
    exact hstrong n
  have S := summable_of_sum_range_le (fun _ => by positivity) H
  refine ⟨memℓp_gen S, ?_⟩
  rw [size, ite_eq_right ht]
  refine le_trans (Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity)
    (S.tsum_le_of_sum_range_le H) (by positivity)) ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd]
  rw [sub_mul, mul_inv_cancel₀ (by linarith), div_eq_mul_inv, ← Real.rpow_two, ← Real.rpow_mul hB]

theorem exponent_pos (hh : 2 < h) : 0 < 1 - 2 / h.toReal := by
  by_cases ht : h = ∞
  · simp [ht]
  have : 2 < h.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) ht).mpr hh
  exact sub_pos.mpr ((div_lt_one (zero_lt_two.trans this)).mpr this)

namespace HasStrongBound

theorem cesaroMean_estimate (ha : HasStrongBound a B) (hh : 2 ≤ h) (hd : 0 ≤ δ)
    (hw : ∀ n : ℕ, √((n : ℝ) + 1) * decreasingRearrangement a n ≤ δ) :
    Memℓp (weighted h (cesaroMean (decreasingRearrangement a))) h ∧
    size h (cesaroMean (decreasingRearrangement a)) ≤ (2 * δ) ^
      (1 - 2 / h.toReal) * (2 * B) ^ (2 / h.toReal) :=
  interp hh (mul_nonneg zero_le_two ha.nn) (by positivity) ha.cesaroMean_nonneg ha.cesaroMean_sum_sq
    (weak_avg hd hw)

theorem mem_cesaroMean (ha : HasStrongBound a B) (hh : 2 ≤ h) :
    Memℓp (weighted h (cesaroMean (decreasingRearrangement a))) h :=
  (ha.cesaroMean_estimate hh ha.nn ha.weak).1

theorem cesaroMean_size_le (ha : HasStrongBound a B) (hh : 2 ≤ h) :
    size h (cesaroMean (decreasingRearrangement a)) ≤ 2 * B := by
  have hB := ha.nn
  refine (ha.cesaroMean_estimate hh ha.nn ha.weak).2.trans ?_
  have hm : 0 ≤ 1 - 2 / h.toReal := by
    rcases hh.eq_or_lt with rfl | hh
    · simp
    · exact (exponent_pos hh).le
  rw [← Real.rpow_add_of_nonneg (by positivity) hm (by positivity),
    sub_add_cancel, Real.rpow_one]

theorem rank_norm_weighted_le (ha : HasStrongBound a B) (n : ℕ) :
    ‖weighted h (decreasingRearrangement a) n‖ ≤ ‖weighted h
      (cesaroMean (decreasingRearrangement a)) n‖ := by
  rw [norm_weighted (ha.good.rank_nonneg _), norm_weighted (ha.cesaroMean_nonneg _)]
  exact mul_le_mul_of_nonneg_left (ha.good.rank_le_cesaroMean _) (weight_nonneg ..)

theorem mem_rank (ha : HasStrongBound a B) (hh : 2 ≤ h) :
    Memℓp (weighted h (decreasingRearrangement a)) h :=
  (ha.mem_cesaroMean hh).mono' ha.rank_norm_weighted_le

theorem rank_size_le (ha : HasStrongBound a B) (hh : 2 ≤ h) :
    size h (decreasingRearrangement a) ≤ size h (cesaroMean (decreasingRearrangement a)) := by
  have hp : h ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hh)
  rw [size_eq_norm hp (ha.mem_rank hh), size_eq_norm hp (ha.mem_cesaroMean hh)]
  exact lp.norm_mono hp ha.rank_norm_weighted_le

theorem avg_mul {B' C : ℝ} {κ : Type*} {v : κ → ℝ}
    (ha : HasStrongBound a B) (hv : HasStrongBound v B') (hh : 2 ≤ h) (hC : 0 ≤ C)
    (he : ∀ n, cesaroMean (decreasingRearrangement a) n ≤ C * cesaroMean (decreasingRearrangement v) n) :
    size h (cesaroMean (decreasingRearrangement a)) ≤ C * size h (cesaroMean (decreasingRearrangement v)) := by
  have hp : h ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hh)
  have : Fact (1 ≤ h) := ⟨le_trans (by norm_num) hh⟩
  rw [size_eq_norm hp (ha.mem_cesaroMean hh), size_eq_norm hp (hv.mem_cesaroMean hh),
    ← Real.norm_of_nonneg hC, ← norm_smul]
  refine lp.norm_mono hp (fun n => ?_)
  change ‖weighted h _ n‖ ≤ ‖C * (weight h n * cesaroMean (decreasingRearrangement v) n)‖
  rw [norm_weighted (ha.cesaroMean_nonneg _), mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (he n) (weight_nonneg ..)).trans (Real.le_norm_self _)

theorem cesaroMean_size_add {B' B'' : ℝ} (ha : HasStrongBound a B)
    (hb : HasStrongBound b B') (hc : HasStrongBound c B'')
    (hh : 2 ≤ h) (hz : ∀ i, a i ≤ b i + c i) :
    size h (cesaroMean (decreasingRearrangement a)) ≤ size h (cesaroMean
      (decreasingRearrangement b)) + size h (cesaroMean (decreasingRearrangement c)) := by
  have hp : h ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hh)
  have : Fact (1 ≤ h) := ⟨le_trans (by norm_num) hh⟩
  rw [size_eq_norm hp (ha.mem_cesaroMean hh), size_eq_norm hp (hb.mem_cesaroMean hh),
    size_eq_norm hp (hc.mem_cesaroMean hh)]
  refine le_trans (lp.norm_mono hp ?_) (norm_add_le (E := lp (fun _ : ℕ => ℝ) h) _ _)
  intro n
  change ‖weighted h _ n‖ ≤ ‖weight h n * cesaroMean (decreasingRearrangement b) n +
    weight h n * cesaroMean (decreasingRearrangement c) n‖
  rw [norm_weighted (ha.cesaroMean_nonneg _), ← mul_add]
  exact le_trans (mul_le_mul_of_nonneg_left (ha.good.cesaroMean_add_le hb.good hc.good hz _)
    (weight_nonneg ..)) (Real.le_norm_self _)

theorem summable_sq (ha : HasStrongBound a B) : Summable fun i => a i ^ 2 :=
  summable_of_sum_le (fun _ => sq_nonneg _) ha.sum_sq

/-- At `h=2`, the ordinary ℓ² norm. -/
theorem size_two (ha : HasStrongBound a B) :
    size 2 (decreasingRearrangement a) = √(∑' i, a i ^ 2) := by
  have hm : MonotoneOn (· ^ 2) (Set.Ici (0 : ℝ)) :=
    fun _ hx _ _ h => pow_le_pow_left₀ hx h _
  have S := summable_of_sum_range_le (fun _ => sq_nonneg _) ha.rank_sum_sq
  have e : ∑' n, decreasingRearrangement a n ^ 2 = ∑' i, a i ^ 2 := by
    apply le_antisymm
    · refine S.tsum_le_of_sum_range_le fun n =>
        ha.good.rank_sum_le (φ := (· ^ 2)) (by norm_num) hm (by fun_prop) (fun s _ => ?_)
      exact ha.summable_sq.sum_le_tsum s fun _ _ => sq_nonneg _
    · exact ha.summable_sq.tsum_le_of_sum_le fun s =>
        le_trans (ha.good.sum_le_rank (φ := (· ^ 2)) (by norm_num) hm s le_rfl)
          (S.sum_le_tsum _ fun _ _ => sq_nonneg _)
  rw [← e]
  simp [size, weighted, weight, Real.sqrt_eq_rpow]

theorem at_size_two (ha : HasStrongBound a B) :
    HasStrongBound a (size 2 (decreasingRearrangement a)) where
  nonneg := ha.nonneg
  nn := size_nonneg ..
  sum_sq s := by
    rw [ha.size_two, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
    exact ha.summable_sq.sum_le_tsum _ fun _ _ => sq_nonneg _

end HasStrongBound

open Filter Topology

/-- Extrapolate the weak-ℓ² smallness to `h > 2` by interpolation. -/
theorem exists_weights (hh : 2 < h)
    (hd : 0 < δ) :
    ∃ (m : ℕ) (w : Fin m → ℝ),
      HasStrongBound w 1 ∧ (∑ i, w i ^ 2) = 1 ∧ size h (cesaroMean (decreasingRearrangement w)) < δ := by
  let H := fun m => ∑ j ∈ range m, 1 / ((j : ℝ) + 1)
  let d := fun m => (√(H m))⁻¹
  have tH : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have td : Tendsto d atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tH)
  let F := fun d : ℝ => (2 * d) ^ (1 - 2 / h.toReal) * (2 * 1) ^ (2 / h.toReal)
  have pos := exponent_pos hh
  have tF : Tendsto (fun m => F (d m)) atTop (𝓝 0) := by
    have : Continuous F := by unfold F; fun_prop (disch := exact pos.le)
    simpa [Function.comp_def, F, Real.zero_rpow pos.ne'] using (this.tendsto _).comp td
  obtain ⟨m, hm, hF⟩ := ((tH.eventually (eventually_gt_atTop 0)).and
    (tF.eventually_lt_const hd)).exists
  change 0 < H m at hm
  let w := fun i : Fin m => d m / √((i.val : ℝ) + 1)
  have hn : 0 ≤ d m := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hw : ∑ i, w i ^ 2 = 1 := by
    calc
      _ = ∑ i : Fin m, d m ^ 2 * (1 / ((i.val : ℝ) + 1)) := by
        apply sum_congr rfl
        intro i _
        unfold w; rw [div_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, mul_one]
      _ = d m ^ 2 * H m := by
        rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => 1 / ((i : ℝ) + 1))]
      _ = 1 := by unfold d; rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']
  have hs : HasStrongBound w 1 :=
    ⟨fun i => div_nonneg hn (Real.sqrt_nonneg _), zero_le_one, fun s =>
      (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans (by rw [hw, one_pow])⟩
  refine ⟨m, w, hs, hw, (hs.cesaroMean_estimate hh.le hn ?_).2.trans_lt hF⟩
  intro n
  rw [← le_div_iff₀' (by positivity)]
  refine csSup_le (s := levels w n) ⟨0, .inl rfl⟩ ?_
  rintro t (rfl | ⟨_, s, hs, h⟩)
  · positivity
  obtain ⟨j, hj, hi'⟩ := exists_mem_notMem_of_card_lt_card
    (show (range n).card < (s.image Fin.val).card by
      rwa [card_range, card_image_of_injective _ Fin.val_injective])
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  have hi' := not_lt.mp (mt mem_range.mpr hi')
  refine (h i hi).trans ?_
  exact div_le_div_of_nonneg_left hn (by positivity)
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hi'))

end OAI.Analysis.SequenceSpaces.Lorentz

end
