module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Psi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.Solve
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Tools
import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set
open scoped Real Topology


open FP

namespace Dig

private def pas (i k : ℕ) : ℂ :=
  if k ≤ i then chooseZ (i+1) k else 0

private theorem pas_det (n : ℕ) : (matN n pas).det ≠ 0 := by
  rw [_root_.Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp [pas, chooseZ]; exact_mod_cast Nat.succ_ne_zero i.val
  · intro i j hij
    simp [pas, not_le.mpr (show i.val < j.val from hij)]

private def moment (a : ℂ) (k : ℕ) :=
  Fan.solveN (k+1) pas (fun i => a^(i+1)) k

open Finset in
private theorem moment_nat (a k : ℕ) :
    moment (a:ℂ) k = ∑ t ∈ range a, (t:ℂ)^k := by
  refine Fan.solveN_eq (fun j => ∑ t ∈ range a, (t:ℂ)^j)
    (pas_det _) ?_ (Nat.lt_succ_self k)
  intro i hi
  rw [← sum_subset (range_mono hi)]
  · simp_rw [mul_sum]
    rw [sum_comm]
    refine (sum_congr rfl ?_).trans
      ((sum_range_sub (fun t : ℕ => (t:ℂ)^(i+1)) a).trans (by simp))
    intro t _
    rw [Nat.cast_add, Nat.cast_one, add_pow, sum_range_succ _ (i+1)]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
    apply sum_congr rfl
    intro j hj
    simp [pas, show j ≤ i from Nat.lt_succ_iff.mp (mem_range.mp hj), chooseZ, mul_comm]
  · intro j _ hj
    simp at hj
    simp [pas, not_le.mpr hj]

open Finset

private theorem geom_err (z : ℂ) (t a : ℝ) (ht : 0 ≤ t)
    (ha : 0 < a) (hz : a ≤ z.re - t) (hz' : 2*t ≤ z.re) (q : ℕ) :
    ‖(z-t)⁻¹ - ∑ k ∈ range q, (t:ℂ)^k * z⁻¹^(k+1)‖ ≤ ulp q / a := by
  have zn := re_le_norm z
  have hzp : 0 < ‖z‖ := by linarith
  have hz0 := norm_pos_iff.mp hzp
  have hant : a ≤ ‖z-t‖ := (by simpa using hz : a ≤ (z-t).re).trans (re_le_norm _)
  have ht0 := norm_pos_iff.mp (ha.trans_le hant)
  simp_rw [pow_succ, ← mul_assoc, ← mul_pow, ← sum_mul]
  apply (le_div_iff₀ ha).mpr
  apply (mul_le_mul_of_nonneg_left hant (norm_nonneg _)).trans
  rw [← norm_mul, sub_mul, inv_mul_cancel₀ ht0, mul_assoc,
    show z⁻¹*(z-t) = 1 - t*z⁻¹ by rw [mul_sub, inv_mul_cancel₀ hz0, mul_comm],
    geom_sum_mul_neg, sub_sub_cancel, norm_pow]
  rw [ulp, ← inv_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul, norm_real, Real.norm_of_nonneg ht, norm_inv, ← div_eq_mul_inv]
  exact (div_le_iff₀ hzp).mpr (by linarith)

private def block (y : ℝ) (a : ℂ) (q : ℕ) :=
  ∑ k ∈ range q, moment a k * (2*a-1 + I*y)⁻¹^(k+1)

private theorem block_err (y : ℝ) (a q : ℕ) (ha : 0 < a) :
    ‖(digamma (2*a + I*y) - digamma (a + I*y)) - block y a q‖ ≤ ulp q := by
  let z := 2*a-1 + I*y
  have hz : z.re = 2*a-1 := by simp [z]
  have id := sum_range_sub' (fun t => digamma (z+1-t)) a
  rw [show z+1-((0:ℕ):ℂ) = 2*a + I*y by unfold z; push_cast; ring,
    show z+1-a = a + I*y by unfold z; ring] at id
  simp_rw [← id, block, moment_nat, sum_mul]
  rw [sum_comm (s := range q), ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => ulp q / a) ?_).trans ?_
  · intro t ht
    have ht' : (t:ℝ)+1 ≤ a := by exact_mod_cast mem_range.mp ht
    rw [show z+1-((t+1:ℕ):ℂ) = z-t by push_cast; ring,
      add_sub_right_comm, digamma_apply_add_one, add_sub_cancel_left]
    · simpa using geom_err z t a (by positivity) (by positivity)
        (by linarith) (by linarith) q
    · intro m h
      have h' := congrArg re h
      simp [hz] at h'
      linarith [Nat.cast_nonneg (α := ℝ) m]
  · simp only [sum_const, card_range, nsmul_eq_mul]
    apply le_of_eq; field_simp

private def subtotal (y : ℝ) (m : ℕ) :=
  ∑ j ∈ range m, block y (2^j) (m+m)

private theorem subtotal_err (y : ℝ) (m : ℕ) :
    ‖(digamma (2^m + I*y) - digamma (1 + I*y)) - subtotal y m‖ ≤ ulp m := by
  have id := sum_range_sub (fun j => digamma (2^j + I*y)) m
  rw [pow_zero] at id
  rw [← id, subtotal, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => ulp (m+m)) ?_).trans ?_
  · intro j _
    rw [pow_succ']
    simpa using block_err y (2^j) (m+m) (by positivity)
  · rw [sum_const, card_range, nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right _ (ulp_pos _).le).trans (pay_bits m m).le
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le

private def estimate (y : ℝ) (m : ℕ) :=
  Real.log ‖2^m + I*y‖ - (subtotal y m).re

private theorem power_re (m : ℕ) : ((2:ℂ)^m).re = 2^m := by
  rw [← ofReal_ofNat, ← ofReal_pow, ofReal_re]

private theorem estimate_err (y : ℝ) (n : ℕ) :
    ‖estimate y (n+1) - (digamma (1+I*y)).re‖ ≤ ulp n := by
  let m := n+1
  let z : ℂ := 2^m + I*y
  have hz : z.re = 2^m := by simp [z, power_re]
  have hs : ‖log z - digamma z‖ ≤ ulp m := by
    rw [norm_sub_rev]
    exact (stirling (by rw [hz]; positivity)).trans (by rw [hz]; exact le_rfl)
  rw [estimate, Real.norm_eq_abs, ← log_re, ← sub_re, ← sub_re]
  apply (abs_re_le_norm _).trans
  rw [sub_right_comm, ← sub_add_sub_cancel (log z) (digamma z), add_sub_assoc]
  exact (norm_add_le ..).trans ((add_le_add hs (subtotal_err y m)).trans (ulp_split n).le)

variable {α : Type} [Code α]

private theorem moments {a : α → ℂ} {k : α → ℕ} (ha : AC a) (hk : F k) :
    AC (fun x => moment (a x) (k x)) := by
  unfold moment pas
  with_reducible_and_instances fun_prop

private theorem blocks {y : α → ℝ} {j q : α → ℕ} (hy : AR y) (hj : F j) (hq : F q) :
    AC (fun x => block (y x) (2^(j x)) (q x)) := by
  have hv : AC (fun x => (2 * 2^(j x) - 1 + I*y x)⁻¹) := by
    apply AF.invC (by with_reducible_and_instances fun_prop) (F.const 0)
    intro x
    apply (re_le_norm _).trans'
    simp [power_re]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j x)]
  unfold block
  refine AF.sum_range hq (AF.mul (moments ?_ ?_) (AF.pow (hv.comp F.ident.fst) ?_)) <;>
    with_reducible_and_instances fun_prop

theorem fast {y : α → ℝ} (hy : AR y) :
    AR (fun x => (digamma (1+I*y x)).re) := by
  apply AF.limit (g := fun x => estimate (y x.1) (x.2+1)) _ (fun x => estimate_err (y x))
  unfold estimate subtotal
  refine AF.sub (AF.logPos ?_ (F.const 0) ?_) (AF.re (AF.sum_range ?_ (blocks ?_ ?_ ?_)))
  · with_reducible_and_instances fun_prop
  · intro x
    apply (re_le_norm _).trans'
    simp [power_re]
    exact one_le_pow₀ (by norm_num)
  all_goals with_reducible_and_instances fun_prop

end Dig
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
