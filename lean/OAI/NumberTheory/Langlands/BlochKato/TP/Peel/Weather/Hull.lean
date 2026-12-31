module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Weather

/-!
# AV Peel: schedule shape

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped NNReal
open Real

namespace Weather

variable (w : Weather)

lemma δsmall : w.δ < 1 :=
  (div_lt_one (by have := w.lp; positivity)).mpr (by
    linarith only [one_le_pow₀ w.l1 (n := 2)])

lemma fee_nn (i) : 0 ≤ w.fee i := by unfold fee; positivity

lemma fee_zero : w.fee 0 = 0 := by simp [fee]

lemma fee_mono : Monotone w.fee := by intro i j e; unfold fee; gcongr

lemma fee_bit (p : ℕ) :
    (w.L:ℝ)*w.h*(p+1:ℝ)^10 ≤ w.fee (block p) := by
  have e : (p:ℝ)+1 ≤ (block p:ℝ)^2 := by
    exact_mod_cast (show p+1 ≤ (block p)^2 from upper_square p)
  unfold fee
  rw [show 20 = 2*10 from rfl, pow_mul]
  gcongr

lemma fee_top : (w.n:ℝ)^5 ≤ w.fee w.last := by
  refine le_trans ?_ (w.fee_bit _)
  have l : 1 ≤ ((40*w.n:ℕ):ℝ)+1 := idx_one _
  apply le_trans _ (le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le w.l1 w.h1))
  apply le_trans _ (pow_le_pow_right₀ l (show 5 ≤ 10 by decide))
  gcongr
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) w.n]

lemma wide (i) : 0 < w.width i := by
  have := w.shape_p; have := w.hp; have := idx_pos i
  unfold width; positivity

lemma part_pos (i) : 0 < w.part i :=
  sub_pos.mpr ((div_lt_one (idx_pos i)).mpr (w.δsmall.trans_le (idx_one _)))

lemma part_le (i) : w.part i ≤ 1 :=
  sub_le_self _ (div_nonneg w.δp.le (idx_pos i).le)

private lemma share (i) :
    (w.fee i + w.h)/w.width i < w.δ / (idx i)^2 := by
  have ci := idx_pos i
  have := w.hp
  calc
    _ ≤ (((w.L:ℝ) * w.h * (idx i)^20 + w.h * (idx i)^20)) / w.width i := by
        apply div_le_div_of_nonneg_right (add_le_add _ _) (w.wide i).le
        · unfold fee
          have up : (i:ℝ) ≤ idx i := le_add_of_nonneg_right zero_le_one
          gcongr
        · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (idx_one _))
    _ = (w.δ/2) / (idx i)^2 := by
        have := w.δp
        unfold width Climate.shape
        field_simp
    _ < _ := by
        gcongr
        exact half_lt_self w.δp

lemma long (i) : w.fee i + w.h ≤ w.width i := by
  apply (div_le_one (w.wide i)).mp
  refine (w.share i).le.trans ((div_le_one (pow_pos (idx_pos _) _)).mpr ?_)
  exact w.δsmall.le.trans (one_le_pow₀ (idx_one _))

lemma slack (i) :
    (w.fee (i+1) + w.h)/w.width (i+1) + w.part i / w.part (i+1) < 1 := by
  have c := idx_pos i
  have s := idx_pos (i+1)
  have := w.δp
  have step : idx (i+1) = idx i + 1 := by simp [idx]
  rw [← lt_sub_iff_add_lt]
  calc
    _ < w.δ / (idx (i+1))^2 := w.share _
    _ ≤ w.δ / (idx i * idx (i+1)) := by
        rw [pow_two]; gcongr; rw [step]; linarith only
    _ ≤ w.δ / (idx i * idx (i+1)) / w.part (i+1) :=
        le_div_self (by positivity) (w.part_pos _) (w.part_le _)
    _ = _ := by
        rw [one_sub_div (w.part_pos _).ne']
        congr 1
        unfold part
        field_simp
        rw [step]
        ring

lemma dock {z : ℝ} (e : w.μ + 1/(w.L:ℝ) ≤ z) (le : z ≤ w.L) :
    (w.h / w.width 0) * (w.part 0 * z) ≤ w.part 0 * z - w.μ := by
  have vl : w.h / w.width 0 ≤ w.δ := by
    simpa [fee_zero, idx] using (w.share 0).le
  have ep : w.part 0 = 1 - w.δ := by simp [part, idx]
  have := w.part_pos 0
  have := w.lp
  have := w.δp
  have zz : 0 ≤ z := (add_nonneg w.pos.le (by positivity)).trans e
  calc
    _ ≤ w.δ * (1 * w.L) :=
        mul_le_mul vl (mul_le_mul (w.part_le _) le zz zero_le_one) (by positivity) (by positivity)
    _ ≤ _ := by
        have v : 4*w.δ * w.L = 1/(w.L:ℝ) := by
          unfold Climate.δ
          field_simp
        rw [ep]
        linarith only [e, v, mul_le_mul_of_nonneg_left le w.δp.le,
          mul_nonneg w.δp.le w.lp.le]

end Weather

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
