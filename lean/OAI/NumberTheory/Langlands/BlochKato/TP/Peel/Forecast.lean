module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Weather

/-!
# AV Peel: schedule accounting

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped NNReal
open Real

namespace Climate

lemma tail_nn (c : Climate) (i) : 0 ≤ c.tail i := tsum_nonneg (fun _ => by dsimp; positivity)

lemma tail_step (c : Climate) (i : ℕ) :
    c.tail i = (i:ℝ)^23 * exp (-c.η*i) + c.tail (i+1) := by
  have e := (summable_nat_add_iff i).mpr (summable_pow_mul_exp_neg_nat_mul 23 c.ηp)
  simpa only [zero_add, add_assoc, add_comm 1 i, tail] using e.tsum_eq_zero_add

end Climate

namespace Weather

variable (w : Weather)

lemma pebble_nn : 0 ≤ w.pebble := by
  have := w.cp
  have := w.nn
  have := w.shape_p
  unfold pebble
  positivity

lemma total (i) : (w.toll i).total = w.pebble*w.count*w.tail (i+1) := by
  rw [w.tail_step (i+1), Nat.cast_add, Nat.cast_one]
  simp only [Toll.total, toll, sub_add_cancel]
  change _ = _ * ((idx i)^23 * exp _ + w.tail (i+2))
  rw [← idx]
  ring

lemma cost_step (i) : (w.toll (i+1)).total ≤ (w.toll i).c := (w.total _).le

lemma total_le : (w.toll 0).total ≤ w.cost := by
  rw [total]
  have := w.nn
  unfold pebble cost
  rw [show w.C*w.shape*w.L*w.σ*w.h*exp (-w.H)*w.count*w.tail 1 =
      w.C*w.shape*w.L*w.count*w.tail 1*w.σ*w.h*exp (-w.H) by ring]
  gcongr
  exact le_max_right _ _

lemma covered (i) {v : ℝ} (hv : v ≤ w.width i * w.L * w.σ) :
    w.C*v / exp (w.toll i).tick ≤ (w.toll i).pay := by
  have := w.nn
  have := w.cp
  have := w.shape_p
  have wn : 0 ≤ w.width i := by unfold width; positivity
  calc
    _ ≤ w.C*(w.width i * w.L * w.σ) / exp (w.H+w.η*idx i) :=
        div_le_div₀ (by positivity) (by gcongr) (exp_pos _)
          (exp_le_exp.mpr (by dsimp [toll]; linarith only))
    _ = _ := by
      simp only [div_eq_mul_inv, exp_neg, exp_add, toll, width, pebble, neg_mul]
      ring

lemma drop (i) : (w.toll i).out w.C + 2 ≤ w.bank i := by
  have e : w.C*w.η = 1/5000 := by
    have := w.cp
    unfold Climate.η
    field_simp
  have gain := mul_nonneg (show 0 ≤ 2*w.count+10 from by have := w.count_p; positivity) w.tune
  simp only [Toll.out, toll]
  rw [mul_add w.C, ← mul_assoc w.C w.η, e]
  have q : w.B*(1+w.H) = 25*(3*w.C + 2*w.count + 10)*(1+w.H) := rfl
  unfold bank idx
  linarith only [gain, q, Nat.cast_nonneg (α:=ℝ) i]

lemma radius_step (i) : (w.toll (i+1)).out w.C ≤ (w.toll i).r := by
  refine (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  change _ ≤ w.bank ((i:ℝ)+1)
  simpa only [Nat.cast_add, Nat.cast_one] using w.drop (i+1)

lemma end_radius : exp ((w.toll 0).out w.C+2) ≤ w.ball := by
  refine (exp_le_exp.mpr (w.drop 0)).trans ?_
  have e : w.bank 0 ≤ log w.unit + w.rate*(1+w.H)^2 := by
    simp only [bank, zero_div, zero_add, mul_zero]
    linarith only [sq_nonneg (w.B*(1+w.H))]
  rw [Nat.cast_zero]
  simpa only [ball, exp_add, exp_log w.unit_pos] using exp_le_exp.mpr e

lemma room (i) :
    w.unit * exp (w.offset - (idx i)^2/1250) ≤ exp (w.toll i).room := by
  have q : w.rate * (1+w.H)^2 ≥ 2*(w.B*(1+w.H))^2 + w.offset := by
    have r : _ ≤ w.rate := le_max_left _ _
    have u := le_mul_of_one_le_right (zero_le_one.trans w.offset_one)
      (one_le_pow₀ (le_add_of_nonneg_right w.tune) (n := 2))
    apply le_trans _ (mul_le_mul_of_nonneg_right r (sq_nonneg _))
    linarith only [u]
  have r : log w.unit + (w.offset - (idx i)^2/1250) ≤ (w.toll i).room := by
    simp only [Toll.room, toll, bank, add_sub_cancel_right]
    linarith only [q, sq_nonneg (idx i / 50 - w.B*(1+w.H))]
  simpa only [exp_add, exp_log w.unit_pos] using exp_le_exp.mpr r

lemma error_room {i} (hi : i ≤ w.last) : w.error ≤ exp (w.toll i).room :=
  calc
    _ ≤ w.q * exp (w.n/4:ℝ) * exp (w.offset - (idx i)^2/1250) := by
        unfold error
        rw [mul_assoc, ← exp_add]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have e := square_shift hi
        rw [Nat.cast_mul, ← idx] at e
        apply exp_le_exp.mpr
        norm_num at e
        linarith only [e, w.offset_one, Nat.cast_nonneg (α:=ℝ) w.n]
    _ ≤ _ := (mul_le_mul_of_nonneg_right w.unit_lower (exp_pos _).le).trans (w.room i)

lemma fair {i} (hi : i ≤ w.last) : (w.toll i).Fair := by
  have r := idx_one i
  have m := le_mul_of_one_le_right w.count_p.le r
  refine ⟨one_le_exp_iff.mp (w.error_one.trans (w.error_room hi)),
    mul_nonneg (mul_nonneg w.pebble_nn w.count_p.le) (w.tail_nn _),
    mul_nonneg w.pebble_nn (by positivity), ?_, ?_⟩
  · change 1 ≤ w.count * idx i - _
    unfold Climate.count at m ⊢
    linarith only [m, Nat.cast_nonneg (α:=ℝ) w.d]
  · exact (le_add_of_nonneg_right w.tune).trans
      (le_add_of_nonneg_right (mul_nonneg w.ηp.le (idx_pos i).le))

lemma fringe_pay : 4 * w.q * w.fringe ≤ exp (w.toll 0).room :=
  calc
    _ = w.unit * (4*w.A) := by unfold unit fringe; ring
    _ ≤ w.unit * exp (w.offset - (idx 0)^2/1250) := by
      have e : (4*w.A) ≤ w.offset - (idx 0)^2/1250 + 1 := by
        simp [idx]; linarith only [w.slack]
      exact mul_le_mul_of_nonneg_left (e.trans (add_one_le_exp _)) w.unit_pos.le
    _ ≤ _ := w.room _

private lemma growth (p : ℕ) {k : ℕ} (hk : k ≤ w.L*(p+1)^10) :
    (k:ℝ)^(1/1000:ℝ) ≤ 100*(w.L:ℝ)^2 + (p+1:ℝ)/400 := by
  have pk : (k:ℝ) ≤ w.L*(idx p)^10 := by unfold idx; exact_mod_cast hk
  calc
    _ ≤ (w.L*(idx p)^10)^(1/1000:ℝ) := by gcongr
    _ ≤ (w.L:ℝ) * √(idx p) := by
      have := idx_pos p
      rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast_mul (by positivity)]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact rpow_le_self_of_one_le w.l1 (by norm_num)
      · rw [sqrt_eq_rpow]
        exact rpow_le_rpow_of_exponent_le (idx_one p) (by norm_num)
    _ ≤ _ := by
      rw [← idx]
      linarith only [sq_nonneg (10*(w.L:ℝ) - √(idx p)/20), sq_sqrt (idx_pos p).le]

lemma allowance (p : ℕ) {k : ℕ} (hk : k ≤ w.L*(p+1)^10) {z : ℝ}
    (hz : z ≤ w.L * (w.q:ℝ) * exp (-(p:ℝ)/100) / √w.h) :
    4*z*w.tendril k ≤ exp (w.toll (block p)).room := by
  let a := 4*w.A*w.L
  let t := -(p:ℝ)/100 + (k:ℝ)^(1/1000:ℝ)
  apply le_trans _ (w.room _)
  calc
    _ ≤ 4*(w.L * (w.q:ℝ) * exp (-(p:ℝ)/100) / √w.h)*w.tendril k :=
        mul_le_mul_of_nonneg_right (by gcongr) (zero_le_one.trans (w.tendril_one k))
    _ = w.unit * (a * exp t) := by
        unfold unit tendril a t
        rw [exp_add]
        ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ w.unit_pos.le
        calc
          _ ≤ exp a * exp t := mul_le_mul_of_nonneg_right
            ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp a)) (exp_pos _).le
          _ ≤ _ := by
            rw [← exp_add]
            apply exp_le_exp.mpr
            unfold t a Climate.offset idx
            linarith only [square_shift (p := p) le_rfl, w.growth p hk,
              sq_nonneg (w.L:ℝ), Nat.cast_nonneg (α:=ℝ) p]

end Weather

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
