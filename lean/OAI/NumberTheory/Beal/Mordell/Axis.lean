module

public import OAI.NumberTheory.Beal.Mordell.Equations
import OAI.NumberTheory.Beal.Mordell.Congruence
import OAI.NumberTheory.Beal.Mordell.Bounds
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity

/-!
Sharpening on the axis (leading coefficient zero). Here the radial test
with witness (1,0) already handles large discriminants. We do the estimate
symbolically to save most of the enumeration in this family.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

open Cubic

variable {f : Cubic ℤ} {m : ℕ} {t : ℤ × ℤ}

private theorem score_upper (h : Case f m t) :
    f.score t < (2 ^ 65) ^ 3 := by
  have he : |f.disc| * (f.F t) ^ 2 ≤ 2 ^ 167 := by
    rw [h.value, ← pow_mul, ← pow_succ', mul_comm m]
    exact h.small
  rw [score]
  calc
    _ ≤ (2 ^ 64) ^ 3 + (|f.disc| + |f.disc|) * (f.F t) ^ 2 :=
      add_le_add ((show Odd 3 by decide).pow_le_pow.mpr h.upper)
        (mul_le_mul_of_nonneg_right (add_le_add_left (le_abs_self _) _) (sq_nonneg _))
    _ < _ := by rw [add_mul]; omega

public theorem Case.axis (h : Case f m t) (ha : f.a = 0) :
    |f.disc| ≤ 204 * f.b ^ 2 := by
  have he : f.A = f.b ^ 2 := by simp [A, ha]
  rw [← he]
  have hb : 0 < f.b := by have := h.normal.shear; omega
  have hp : 0 < f.A := he.symm ▸ by positivity
  have hv : 0 < f.F t := by rw [h.value]; exact pow_pos (by have := h.two; omega) _

  by_contra! big
  let D := det (1, 0) t
  have hd : D ≠ 0 := by
    intro hz
    have : t.2 = 0 := by simpa [D, det] using hz
    exact hv.ne' (by simp [F, this, ha])

  have hdet : 68 ^ 5 ≤ 3 * |D| := by
    apply (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 68) h.five).trans
    apply le_of_mul_le_mul_right _ (show 0 < (3 * f.A) ^ m from by positivity)
    calc
      _ = (204 * f.A) ^ m := by rw [← mul_pow, ← mul_assoc]; rfl
      _ ≤ f.F t := h.value.symm ▸ pow_le_pow_left₀ (by positivity) big.le _
      _ ≤ _ := by
        apply Int.le_of_dvd (by positivity)
        rw [mul_right_comm, ← abs_of_pos (by positivity : 0 < 3 * (3 * f.A) ^ m), ← abs_mul, dvd_abs]
        have hdiv := h.det_congruence (p := (1, 0)) dvd_rfl (by simp [F_one, ha]) (dvd_mul_right ..)
        rwa [H_one] at hdiv

  exact lt_irrefl _ (calc
    (f.A * 2 ^ 65) ^ 3 ≤ (|f.disc| * D ^ 2) ^ 3 := by
      have hd2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 480000000) (show _ ≤ |D| by omega) 2
      rw [sq_abs] at hd2
      gcongr ?_ ^ _
      exact (show _ ≤ (204 * f.A) * 480000000 ^ 2 by omega).trans (by gcongr)
    _ ≤ _ := h.valid.score_bound
    _ < _ := by
      rw [show f.score (1, 0) = f.A ^ 3 by simp [score, F_one, H_one, ha], mul_pow]
      exact mul_lt_mul_of_pos_left (score_upper h) (by positivity))

end OAI.NumberTheory.Beal.Mordell
