module

public import OAI.ArithmeticGeometry.Langlands.PadicAlg

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial norm estimates over ℚp
-/

public section
namespace OAI.ArithmeticGeometry.Langlands.PadicAlg

open IsUltrametricDist

variable (p : ℕ) [Fact p.Prime]

lemma one_lt_real : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
lemma real_pos : 0 < (p : ℝ) := zero_lt_one.trans (one_lt_real p)
lemma inv_pos_real : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (real_pos p)
lemma pinv_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_real p)
lemma inv_pow_le (n : ℕ) (hn : n ≠ 0) : (p : ℝ)⁻¹ ^ n ≤ (p : ℝ)⁻¹ :=
  pow_le_of_le_one (inv_pos_real p).le (pinv_lt_one p).le hn

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A]
  {x y : A} {R S : ℝ}

lemma norm_add_pow_sub_le_mul (hS : 0 ≤ S) (hS1 : S ≤ 1)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ S * R) :
    ‖(x+y)^p - (x^p + y^p)‖ ≤ (p : ℝ)⁻¹ * S * R^p := by
  have hp := (Fact.out : p.Prime)
  have hR := (norm_nonneg _).trans hx
  rw [add_pow, Finset.sum_range_succ,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
    Nat.sub_self, pow_zero, mul_one, one_mul]
  rw [add_rotate, add_assoc, add_sub_cancel_right]
  apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i hi
  have ⟨hi0, hi⟩ := Finset.mem_erase.mp hi
  have hlt := Finset.mem_range.mp hi
  obtain ⟨m, hm⟩ := hp.dvd_choose_self hi0 hlt
  have h : ‖(p.choose i : A)‖ ≤ (p : ℝ)⁻¹ := by
    rw [hm, Nat.cast_mul, norm_p_mul]
    exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _ _)
  refine (norm_mul_le _ _).trans ?_
  calc
    _ ≤ (R^i * (S*R)^(p-i)) * (p : ℝ)⁻¹ := by
      apply mul_le_mul _ h (norm_nonneg _) (by positivity)
      apply (norm_mul_le _ _).trans
      gcongr
      · exact (_root_.norm_pow_le _ _).trans (by gcongr)
      · exact (_root_.norm_pow_le _ _).trans (by gcongr)
    _ = (p : ℝ)⁻¹ * S^(p-i) * R^p := by
      rw [mul_pow, ← show R^i * R^(p-i) = R^p by rw [← pow_add, Nat.add_sub_cancel' hlt.le]]
      ring
    _ ≤ _ := by gcongr; exact pow_le_of_le_one hS hS1 (by omega)

lemma norm_add_pow_sub_le (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(x+y)^p - (x^p + y^p)‖ ≤ (p : ℝ)⁻¹ * R^p := by
  simpa using norm_add_pow_sub_le_mul p zero_le_one le_rfl hx (y := y) (by rwa [one_mul])

lemma norm_pow_sub_le_max (hS : 0 ≤ S) (hS1 : S ≤ 1)
    (hy : ‖y‖ ≤ R) (hxy : ‖x - y‖ ≤ S * R) :
    ‖x^p - y^p‖ ≤ max (S^p) ((p : ℝ)⁻¹ * S) * R^p := by
  have hR := (norm_nonneg _).trans hy
  have h := norm_add_pow_sub_le_mul p hS hS1 hy hxy
  rw [add_sub_cancel, ← sub_sub] at h
  rw [← sub_add_cancel (x^p - y^p) ((x-y)^p)]
  refine (norm_add_le_max _ _).trans (max_le (h.trans (by gcongr; exact le_max_right _ _)) ?_)
  calc
    _ ≤ (S * R)^p := (_root_.norm_pow_le _ _).trans (by gcongr)
    _ ≤ _ := by rw [mul_pow]; gcongr; exact le_max_left _ _

lemma norm_pow_sub_le (hS : 0 ≤ S) (hS1 : S ≤ (p : ℝ)⁻¹)
    (hy : ‖y‖ ≤ R) (hxy : ‖x - y‖ ≤ S * R) :
    ‖x^p - y^p‖ ≤ (p : ℝ)⁻¹ * S * R^p := by
  have hS' := hS1.trans (pinv_lt_one p).le
  apply (norm_pow_sub_le_max p hS hS' hy hxy).trans
  rw [max_eq_right]
  refine (pow_le_pow_of_le_one hS hS' (Fact.out : p.Prime).two_le).trans ?_
  rw [sq]
  gcongr

lemma norm_pow_pow_sub_le (k : ℕ)
    (hy : ‖y‖ ≤ R) (hxy : ‖x - y‖ ≤ (p : ℝ)⁻¹ * R) :
    ‖x^p^k - y^p^k‖ ≤ (p : ℝ)⁻¹^(k+1) * R^p^k := by
  induction k with
  | zero => simpa using hxy
  | succ k ih =>
    rw [pow_succ p, pow_mul, pow_mul, pow_mul, pow_succ']
    apply norm_pow_sub_le p (by positivity) (inv_pow_le p _ (by omega)) _ ih
    exact (_root_.norm_pow_le _ _).trans (by gcongr)

end OAI.ArithmeticGeometry.Langlands.PadicAlg
