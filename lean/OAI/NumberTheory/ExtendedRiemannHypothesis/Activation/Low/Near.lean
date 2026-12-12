module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LogInterval
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Tent

/-!
# Straight sensor centered at one scale

The simple tents used for low and high sensors. The positive part reaches
slope near `a` about scale `S`, falling steeply to zero on either side.
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent

open Real

variable {a C S : ℝ}

/-- Straight tent with target depth `a` at `S`, losing `C` times distance from `S`. -/
def near (ha : 0 < a) (hC : a < C) (hS : 0 < S) : Tent :=
  have hC' := ha.trans hC
  have hp := mul_pos hC' hS
  .straight ⟨a + C, -(C * S)⟩ ⟨a - C, C * S⟩ (add_pos ha hC') (sub_neg.mpr hC)
    (neg_neg_of_pos hp) ((neg_neg_of_pos hp).trans hp)

variable (ha : 0 < a) (hC : a < C) (hS : 0 < S) {s r : ℝ}

lemma f_near (s : ℝ) : (near ha hC hS).f s = a * s + C * (s - S) := by
  simp only [near, f_straight, Line.mk_apply]
  ring

lemma g_near (s : ℝ) : (near ha hC hS).g s = a * s - C * (s - S) := by
  simp only [near, g_straight, Line.mk_apply]
  ring

lemma W_near (s : ℝ) : (near ha hC hS).W s = a * s - C * |s - S| := by
  rw [W, f_near, g_near, sub_eq_add_neg (a * s), min_add_add_left]
  have hm (x : ℝ) : min x (-x) = -|x| := by
    change min x (-x) = -max x (-x)
    simpa only [min_comm, neg_neg] using min_neg_neg x (-x)
  rw [hm, abs_mul, abs_of_pos (ha.trans hC)]
  rfl

lemma near_left (hs : s < S) : (near ha hC hS).f s < (near ha hC hS).g s := by
  rw [f_near, g_near]
  linarith only [mul_neg_of_pos_of_neg (ha.trans hC) (sub_neg.mpr hs)]

lemma near_right (hs : S < s) : (near ha hC hS).g s < (near ha hC hS).f s := by
  rw [f_near, g_near]
  linarith only [mul_pos (ha.trans hC) (sub_pos.mpr hs)]

lemma near_peak (s : ℝ) : (near ha hC hS).W s ≤ a * S := by
  rw [W_near]
  have : a * (s - S) ≤ C * |s - S| := calc
    _ ≤ a * |s - S| := mul_le_mul_of_nonneg_left (le_abs_self _) ha.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hC.le (abs_nonneg _)
  linarith only [this]

lemma near_validCut (hs : 0 < s) (hs' : s ≤ S / 2) : (near ha hC hS).ValidCut s := by
  refine ⟨hs, ?_, (near_left _ _ _ (hs'.trans_lt (half_lt_self hS))).le⟩
  rw [f_near]
  have hn : s - S ≤ -s := by linarith
  linarith only [mul_le_mul_of_nonneg_left hn (ha.trans hC).le,
    mul_le_mul_of_nonneg_right hC.le hs.le]

lemma near_reach (hs : 0 < s) (hr : r ≤ 1) (h : |log s - log S| ≤ r) :
    (a - C * (2 * r)) * s ≤ (near ha hC hS).W s := by
  rw [W_near, sub_mul, mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (abs_sub_le_of_log_close hs hS hr h) (ha.trans hC).le) _

lemma near_support (hr : r ≤ 1) (hsteep : 2 * a < C * r)
    (h : 0 ≤ (near ha hC hS).W s) : 0 < s ∧ |log s - log S| < r := by
  let t := near ha hC hS
  have hs : 0 < s :=
    lt_of_not_ge fun hn => (not_lt_of_ge (h.trans (min_le_left _ _)))
      ((t.f_mono hn).trans_lt t.f_neg)
  refine ⟨hs, lt_of_not_ge fun hfar => ?_⟩
  rw [W_near, sub_nonneg] at h
  have hd := le_abs_sub_of_log_far hs hS hr hfar
  linarith only [h, mul_le_mul_of_nonneg_left hd (ha.trans hC).le,
    mul_lt_mul_of_pos_right hsteep hs]

lemma near_small :
    let t := near ha hC hS
    |t.row.a| ≤ 2 * C ∧ (∀ i, |(t.head i).a| ≤ 2 * C) ∧ ∀ j, |(t.side j).a| ≤ 2 * C := by
  refine ⟨?_, fun _ => ?_, fun j => Empty.elim j⟩
  · change |a - C| ≤ 2 * C
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change |a + C| ≤ 2 * C
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent
