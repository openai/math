module

public import OAI.NumberTheory.Beal.Band

/-!
# Successive bands for multiplexing

 A sensor multiplexes successive dilates of a
base band `B`, each shifted by `B.len` in log frequency.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor

/-- Ratio below one. -/
def ratio (B : Band) : ℝ := B.lo / B.hi

theorem ratio_pos (B : Band) : 0 < ratio B := div_pos B.pos B.hi_pos
theorem ratio_lt (B : Band) : ratio B < 1 := (div_lt_one B.hi_pos).mpr B.lt

/-- Band in slot number `j`. -/
def bandAt (B : Band) (j : ℕ) : Band :=
  B.scale ((ratio B)^j)⁻¹ (inv_pos.mpr (pow_pos (ratio_pos _) _))

theorem bandAt_lo (B : Band) (j : ℕ) :
    (bandAt B j).lo = B.lo / (ratio B)^j := by simp [bandAt, div_eq_inv_mul]

theorem bandAt_hi (B : Band) (j : ℕ) :
    (bandAt B j).hi = B.hi / (ratio B)^j := by simp [bandAt, div_eq_inv_mul]

@[simp] theorem bandAt_zero (B : Band) : bandAt B 0 = B := by
  ext <;> simp [bandAt]

@[simp] theorem ratio_scale (B : Band) (d : ℝ) (hd : 0 < d) :
    ratio (B.scale d hd) = ratio B := by
  simp [ratio, mul_div_mul_left _ _ hd.ne']

@[simp] theorem bandAt_scale (B : Band) (d : ℝ) (hd : 0 < d) (j : ℕ) :
    bandAt (B.scale d hd) j = (bandAt B j).scale d hd := by
  ext <;> simp [bandAt, mul_left_comm]

@[simp] theorem ratio_bandAt (B : Band) (j : ℕ) : ratio (bandAt B j) = ratio B :=
  ratio_scale ..

variable {N : ℕ}

/-- Truncated geometric law (terminal slot gets entire tail). -/
def prob (B : Band) (j : Fin (N+1)) : ℝ :=
  ratio B ^ j.val * (if j = Fin.last N then 1 else 1 - ratio B)

theorem prob_pos (B : Band) (j : Fin (N+1)) : 0 < prob B j := by
  apply mul_pos (pow_pos (ratio_pos B) _)
  split
  · exact zero_lt_one
  · exact sub_pos.mpr (ratio_lt B)

@[simp] theorem prob_scale (B : Band) (d : ℝ) (hd : 0 < d) (j : Fin (N+1)) :
    prob (B.scale d hd) j = prob B j := by simp [prob]

theorem prob_zero (B : Band) : prob B (0 : Fin (N+2)) = 1 - ratio B := by
  simp [prob]

theorem prob_succ (B : Band) (j : Fin (N+1)) :
    prob B j.succ = ratio B * prob B j := by
  simp [prob, pow_succ', ← Fin.succ_last, mul_assoc]

theorem sum_prob (B : Band) (N : ℕ) : ∑ j : Fin (N+1), prob B j = 1 := by
  induction N with
  | zero => simp [prob]
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    simp [prob_zero, prob_succ, ← Finset.mul_sum, ih]

end OAI.NumberTheory.Beal.Sensor
