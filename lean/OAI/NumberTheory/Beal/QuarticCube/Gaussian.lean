module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Primitive sum of two squares equal to odd power
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.QuarticCube

open Zsqrtd

private theorem unit_fourth {u : GaussianInt} (hu : IsUnit u) : u ^ 4 = 1 := by
  rcases u with ⟨a, b⟩
  have h : a ^ 2 + b ^ 2 = 1 := by
    simpa [norm_def, sq] using (norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mpr hu
  have ha : |a| ≤ 1 := by
    apply (sq_le_sq.mp (show a ^ 2 ≤ 1 ^ 2 by linarith [sq_nonneg b])).trans
    decide
  have hb : |b| ≤ 1 := by
    apply (sq_le_sq.mp (show b ^ 2 ≤ 1 ^ 2 by linarith [sq_nonneg a])).trans
    decide
  rw [abs_le] at ha hb
  rcases ha with ⟨ha, ha'⟩
  rcases hb with ⟨hb, hb'⟩
  revert h
  interval_cases a <;> interval_cases b <;> decide

private theorem unit_pow_pow {u : GaussianInt} (hu : IsUnit u) {n : ℕ} (hn : Odd n) :
    (u ^ n) ^ n = u := by
  rcases hn with ⟨k, rfl⟩
  rw [← pow_mul, show (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 by ring,
    pow_succ, pow_mul, unit_fourth hu, one_pow, one_mul]

private theorem conj_coprime {x y : ℤ} (hxy : IsCoprime x y) (hpar : Odd (x + y)) :
    IsCoprime (⟨x, y⟩ : GaussianInt) (star (⟨x, y⟩ : GaussianInt)) := by
  let u : GaussianInt := ⟨x, y⟩
  have h : IsCoprime u.norm (2 * x) := by
    rw [show u.norm = x ^ 2 + y ^ 2 by simp [u, norm_def, sq]]
    refine IsCoprime.mul_right (Int.isCoprime_two_right.mpr ?_) ?_
    · simpa [Int.odd_add, Int.odd_pow, Int.even_pow] using hpar
    · rw [sq x]
      exact hxy.symm.pow_left.mul_add_left_left _
  have h' : IsCoprime u (star u + u * 1) := by
    have : star u + u * 1 = ((2 * x : ℤ) : GaussianInt) := by
      rw [mul_one]
      ext <;> simp [u, star, two_mul]
    rw [this]
    apply h.intCast.of_isCoprime_of_dvd_left
    rw [norm_eq_mul_conj]
    exact dvd_mul_right ..
  exact h'.of_add_mul_left_right

public theorem gaussian {x y z : ℤ} {n : ℕ}
    (hn : Odd n) (hxy : IsCoprime x y) (hpar : Odd (x + y))
    (hz : x ^ 2 + y ^ 2 = z ^ n) :
    ∃ a b : ℤ, (⟨a, b⟩ : GaussianInt) ^ n = ⟨x, y⟩ ∧ a ^ 2 + b ^ 2 = z ∧ IsCoprime a b := by
  let u : GaussianInt := ⟨x, y⟩
  have hu : u.norm = z ^ n := by simpa [u, norm_def, sq] using hz
  have hprod : u * star u = (z : GaussianInt) ^ n := by
    rw [← norm_eq_mul_conj, hu, Int.cast_pow]
  obtain ⟨d, v, hv⟩ := exists_associated_pow_of_mul_eq_pow' (conj_coprime hxy hpar) hprod
  let w : GaussianInt := d * (v : GaussianInt) ^ n
  have hw : w ^ n = u := by
    unfold w
    rw [mul_pow, unit_pow_pow v.isUnit hn]
    exact hv
  refine ⟨w.re, w.im, hw, ?_, ?_⟩
  · rw [show w.re ^ 2 + w.im ^ 2 = normMonoidHom w by
      change _ = w.norm
      simp [norm_def, sq]]
    apply hn.pow_injective
    change normMonoidHom w ^ n = z ^ n
    rw [← map_pow, hw]
    exact hu
  · exact isCoprime_of_dvd_isCoprime (a := u) hxy
      (hw ▸ dvd_pow_self w (show n ≠ 0 by obtain ⟨k, hk⟩ := hn; omega))

end OAI.NumberTheory.Beal.QuarticCube
