module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.CatalystInput.Catalyst

/-!
# Catalyst bookkeeping
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

variable (C : ℕ) (H p v : ℝ) (M : ℕ)

/-- Radius for a single acquisition. -/
def bill := 100 * H * (100 * H * (6 * (H ^ C * p) * p))

variable {H p}

lemma four_le : 4 ≤ (2 * C + 400 : ℝ) := by linarith [(C.cast_nonneg (α := ℝ))]

lemma bill_pos (hh : 0 < H) (hp : 0 < p) : 0 < bill C H p := by
  unfold bill; positivity

lemma bill_radius (hh : 2 ≤ H) (hp : 1 ≤ p) :
    4 * bill C H p ≤ (H * p) ^ (2 * C + 400 : ℝ) := by
  have h1 : 1 ≤ H := by linarith
  have h0 := one_pos.trans_le h1
  have p0 := one_pos.trans_le hp
  rw [← show (↑(2 * C + 400 : ℕ) : ℝ) = 2 * C + 400 by norm_cast, Real.rpow_natCast, mul_pow]
  calc
    _ = (240000 * H^(C + 2)) * p^2 := by unfold bill; ring
    _ ≤ (H^18 * H^(C + 2)) * p^2 := by
      have c : (240000 : ℝ) ≤ H^18 :=
        le_trans (by norm_num : (240000 : ℝ) ≤ 2^18)
          (pow_le_pow_left₀ (by norm_num) hh _)
      gcongr
    _ ≤ _ := by rw [← pow_add]; gcongr H ^ ?_ * p ^ ?_ <;> omega

lemma affordable (hh : 1 ≤ H) (hp : 1 ≤ p) {k : ℝ} (hk : 1 ≤ k) :
    p ≤ (H * p) ^ k :=
  (le_mul_of_one_le_left (by linarith) hh).trans (Real.self_le_rpow_of_one_le
    (one_le_mul_of_one_le_of_one_le hh hp) hk)

lemma price_two [NeZero M] (hv : 0 ≤ v) (hh : 0 < H) :
    C * v * (1 + Real.log M) / H + 192 * v / H +
      (C * v * (1 + Real.log M) / H + 192 * v / H)
    ≤ (2 * C + 400 : ℝ) * v * (1 + Real.log M) / H := by
  have hl : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast NeZero.pos M)
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hv, mul_nonneg hv hl]) hh.le

lemma fee {m : ℕ} [NeZero M] (e : (M : ℝ) = p * m) :
    30 * (H ^ C * p / m)^2 ≤ (6 * (H ^ C * p) * p / M)^2 := by
  have hp : p ≠ 0 := left_ne_zero_of_mul (by rw [← e]; exact_mod_cast NeZero.ne M)
  rw [e, mul_comm p (m : ℝ), mul_div_mul_right _ _ hp, mul_div_assoc 6, mul_pow 6]
  gcongr
  norm_num

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
