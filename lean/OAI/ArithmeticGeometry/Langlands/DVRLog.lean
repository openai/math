module

public import OAI.ArithmeticGeometry.Langlands.DVRHull
public import OAI.RingTheory.Langlands.LogDefs
import OAI.RingTheory.Langlands.LogBasic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Logarithm on principal units in an equicharacteristic-zero DVR

For multiplicativity we differentiate the truncated polynomial, using
an interpolation parameter.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open RingTheory.Langlands

variable {A : Type} [CommRing A]

/-- Truncate after degree `n`. -/
@[expose] def logTrunc (x : A) (n : ℕ) : A := ∑ j ∈ Finset.range n, pLogTerm x j

@[simp] theorem logTrunc_zero (x : A) : logTrunc x 0 = 0 := Finset.sum_range_zero _

theorem logTrunc_succ (x : A) (n : ℕ) :
    logTrunc x (n + 1) = logTrunc x n + pLogTerm x n :=
  Finset.sum_range_succ _ _

@[simp] theorem logTrunc_one (n : ℕ) : logTrunc (1 : A) n = 0 := by
  simp [logTrunc, pLogTerm]

theorem logTrunc_approx {t x : A} (hx : t ∣ 1 - x) {m n : ℕ} (hmn : m ≤ n) :
    t ^ (m + 1) ∣ logTrunc x n - logTrunc x m := by
  induction n, hmn using Nat.le_induction with
  | base => rw [sub_self]; exact dvd_zero _
  | succ n h ih =>
    rw [logTrunc_succ, add_sub_right_comm]
    refine dvd_add ih (dvd_neg.mpr (dvd_mul_of_dvd_right ?_ _))
    exact (pow_dvd_pow_of_dvd hx _).trans (pow_dvd_pow _ (Nat.succ_le_succ h))

section Trunc

variable (R : Type) [Field R] [CharZero R] [Algebra R A]
include R

theorem map_logTrunc {B F : Type} [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (x : A) (n : ℕ) :
    f (logTrunc x n) = logTrunc (f x) n := by
  rw [logTrunc, map_sum]
  exact Finset.sum_congr rfl (fun j _ =>
    map_pLogTerm f x j (isUnit_natCast_of_algebra R _ j.succ_ne_zero))

open Polynomial

private theorem derivative_term (z : A[X]) (n : ℕ) :
    derivative (pLogTerm z n) = (1 - z) ^ n * derivative z := by
  rw [pLogTerm_eq R, map_neg, derivative_smul, derivative_pow, map_sub, derivative_one]
  have hn : ((n + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  rw [zero_sub, map_natCast, Nat.add_sub_cancel, mul_assoc, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul R, inv_smul_smul₀ hn, mul_neg, neg_neg]

private theorem derivative_trunc (z : A[X]) (n : ℕ) :
    derivative (logTrunc z n) * z = derivative z * (1 - (1 - z) ^ n) := by
  induction n with
  | zero => rw [logTrunc_zero, map_zero, zero_mul, pow_zero, sub_self, mul_zero]
  | succ n ih =>
    rw [logTrunc_succ, map_add, add_mul, ih, derivative_term R, pow_succ]
    ring

private theorem nil_derivative {z t : A[X]} (hz : t ∣ 1 - z) {n : ℕ} (ht : t ^ n = 0) :
    derivative (logTrunc z n) * z = derivative z := by
  have : (1 - z) ^ n = 0 := zero_dvd_iff.mp (ht ▸ pow_dvd_pow_of_dvd hz n)
  rw [derivative_trunc R, this, sub_zero, mul_one]

private theorem derivative_trunc_mul {x y t : A[X]} (hx : t ∣ 1 - x) (hy : t ∣ 1 - y)
    {n : ℕ} (ht : t ^ n = 0) :
    derivative (logTrunc (x * y) n - (logTrunc x n + logTrunc y n)) = 0 := by
  have hxy : t ∣ 1 - x * y := by
    rw [show 1 - x * y = (1 - x) + x * (1 - y) by ring]
    exact dvd_add hx (dvd_mul_of_dvd_right hy _)
  have : IsNilpotent (1 - x * y) := ⟨n, zero_dvd_iff.mp (ht ▸ pow_dvd_pow_of_dvd hxy n)⟩
  have hu : IsUnit (x * y) := by simpa using this.isUnit_one_sub
  apply hu.mul_right_cancel
  rw [zero_mul, map_sub, sub_mul, nil_derivative R hxy ht, map_add, add_mul, sub_eq_zero,
    ← mul_assoc _ x y, nil_derivative R hx ht, mul_left_comm _ x y, nil_derivative R hy ht,
    derivative_mul]

theorem logTrunc_mul_nil {x y t : A} (hx : t ∣ 1 - x) (hy : t ∣ 1 - y)
    {n : ℕ} (ht : t ^ n = 0) :
    logTrunc (x * y) n = logTrunc x n + logTrunc y n := by
  have : IsAddTorsionFree A := ⟨fun {m} hm a b h =>
    (isUnit_natCast_of_algebra R m hm).mul_left_cancel (by simpa [nsmul_eq_mul] using h)⟩
  let f (a : A) := 1 - C (1 - a) * X
  have hf (a : A) (ha : t ∣ 1 - a) : C t ∣ 1 - f a := by
    simpa only [f, sub_sub_cancel] using dvd_mul_of_dvd_left (map_dvd C ha) X
  have hd := derivative_trunc_mul R (hf x hx) (hf y hy) (n := n) (by rw [← map_pow, ht, map_zero])
  have h (z : A[X]) (hz : derivative z = 0) : evalRingHom 1 z = evalRingHom 0 z := by
    rw [eq_C_of_derivative_eq_zero hz]
    simp
  have e := h _ hd
  simp only [map_sub, map_add, map_logTrunc R] at e
  simpa [f, sub_eq_zero] using e

theorem logTrunc_mul_mod {x y t : A} (hx : t ∣ 1 - x) (hy : t ∣ 1 - y) (n : ℕ) :
    t ^ n ∣ logTrunc (x * y) n - (logTrunc x n + logTrunc y n) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
    map_sub, map_add, map_logTrunc R, map_logTrunc R, map_logTrunc R, map_mul, sub_eq_zero]
  let q := Ideal.Quotient.mk (Ideal.span {t ^ n})
  apply logTrunc_mul_nil R (t := q t)
  · simpa only [map_sub, map_one] using map_dvd q hx
  · simpa only [map_sub, map_one] using map_dvd q hy
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

end Trunc

namespace CompleteDVR

variable {R k : Type} [Field R] [Field k] [Algebra R A] [Algebra R k]
variable {θ : A →ₐ[R] k} {t : A} (D : CompleteDVR θ t)
include D

private theorem exists_log (x : A) :
    ∃ y, θ x = 1 → ∀ n : ℕ, t ^ n ∣ y - logTrunc x n := by
  by_cases hx : θ x = 1
  · have hd : t ∣ 1 - x := by rw [← D.eq_zero_iff, map_sub, map_one, hx, sub_self]
    obtain ⟨y, hy⟩ := D.prec (a := logTrunc x)
      (fun hm => (pow_dvd_pow _ (Nat.le_succ _)).trans (logTrunc_approx hd hm))
    exact ⟨y, fun _ => hy⟩
  · exact ⟨0, fun h => (hx h).elim⟩

/-- Formal logarithm, used on the principal units. -/
def log (x : A) : A := (D.exists_log x).choose

theorem log_mod {x : A} (hx : θ x = 1) (n : ℕ) : t ^ n ∣ D.log x - logTrunc x n :=
  (D.exists_log x).choose_spec hx n

omit D in
private theorem trans {d a b c : A} (h : d ∣ a - b) (h' : d ∣ b - c) : d ∣ a - c :=
  sub_add_sub_cancel a b c ▸ dvd_add h h'

theorem log_approx {x : A} (hx : θ x = 1) (n : ℕ) :
    t ^ (n + 1) ∣ D.log x - logTrunc x n := by
  have hd : t ∣ 1 - x := by rw [← D.eq_zero_iff, map_sub, map_one, hx, sub_self]
  exact trans (D.log_mod hx (n + 1)) (logTrunc_approx hd (Nat.le_succ n))

theorem residue_log {x : A} (hx : θ x = 1) : θ (D.log x) = 0 := by
  rw [D.eq_zero_iff]
  simpa using D.log_approx hx 0

variable [CharZero R]

theorem log_mul {x y : A} (hx : θ x = 1) (hy : θ y = 1) :
    D.log (x * y) = D.log x + D.log y := by
  have dx : t ∣ 1 - x := by rw [← D.eq_zero_iff, map_sub, map_one, hx, sub_self]
  have dy : t ∣ 1 - y := by rw [← D.eq_zero_iff, map_sub, map_one, hy, sub_self]
  have hxy : θ (x * y) = 1 := by rw [map_mul, hx, hy, mul_one]
  refine D.sep_sub fun n => trans (D.log_mod hxy n)
    (trans (logTrunc_mul_mod R dx dy n) (dvd_sub_comm.mp ?_))
  rw [add_sub_add_comm]
  exact dvd_add (D.log_mod hx n) (D.log_mod hy n)

theorem map_log {B l F : Type} [CommRing B] [Field l] [Algebra R B] [Algebra R l]
    {ψ : B →ₐ[R] l} {u : B} (D' : CompleteDVR ψ u)
    [FunLike F A B] [RingHomClass F A B]
    (f : F) (ht : u ∣ f t) {x : A} (hx : θ x = 1) :
    f (D.log x) = D'.log (f x) := by
  have hx' : ψ (f x) = 1 := by
    rw [← sub_eq_zero, ← map_one ψ, ← map_sub, D'.eq_zero_iff, ← map_one f, ← map_sub]
    exact ht.trans (map_dvd f (by rw [← D.eq_zero_iff, map_sub, hx, map_one, sub_self]))
  apply D'.sep_sub
  intro n
  refine trans ?_ (dvd_sub_comm.mp (D'.log_mod hx' n))
  rw [← map_logTrunc R, ← map_sub]
  apply (pow_dvd_pow_of_dvd ht n).trans
  rw [← map_pow]
  exact map_dvd f (D.log_mod hx n)

end CompleteDVR
end OAI.ArithmeticGeometry.Langlands
