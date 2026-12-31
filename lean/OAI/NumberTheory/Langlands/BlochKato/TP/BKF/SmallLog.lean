module

public import OAI.RingTheory.Langlands.LogBasic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring

/-!
## Logarithms of unipotents

Adapts the proof in `OAI.ArithmeticGeometry.Langlands.DVRLog` : differentiate the identity
along a path with one factor varying from 1 to x. Here we assume only
nilpotence individually, and allow higher universes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open RingTheory.Langlands

variable {A B : Type*} [CommRing A] [CommRing B] {x y : A}

def truncLog (x : A) (n : ℕ) := ∑ j ∈ Finset.range n, pLogTerm x j

def nilLog (x : A) := truncLog x (nilpotencyClass (1 - x))

lemma nilLog_eq {n : ℕ} (h : (1 - x) ^ n = 0) : nilLog x = truncLog x n := by
  have same {i j : ℕ} (hi : (1 - x) ^ i = 0) (le : i ≤ j) : truncLog x j = truncLog x i := by
    induction j, le using Nat.le_induction with
    | base => rfl
    | succ j le ih =>
      have e : (1 - x) ^ (j + 1) = 0 := pow_eq_zero_of_le (le.trans (Nat.le_succ _)) hi
      rw [← ih, truncLog, Finset.sum_range_succ, pLogTerm, e, mul_zero, neg_zero, add_zero]; rfl
  rcases le_total n (nilpotencyClass (1 - x)) with le|le
  · exact same h le
  exact (same (pow_nilpotencyClass ⟨n, h⟩) le).symm

lemma nilLog_one : nilLog (1 : A) = 0 := by simp [nilLog, truncLog, pLogTerm]

def Near (x : A) := IsNilpotent (1 - x)

namespace Near

lemma unit (hx : Near x) : IsUnit x := by simpa using IsNilpotent.isUnit_one_sub hx
lemma one : Near (1 : A) := by simp [Near]
lemma map (hx : Near x) (f : A →+* B) : Near (f x) := by simpa [Near] using IsNilpotent.map hx f

lemma mul (hx : Near x) (hy : Near y) : Near (x * y) := by
  rw [Near, show 1 - x * y = (1 - x) + x * (1 - y) by ring]
  exact (Commute.all ..).isNilpotent_add hx ((Commute.all ..).isNilpotent_mul_left hy)

lemma of_mul (h : Near (x * y)) (hx : Near x) : Near y := by
  rw [Near, show 1 - y = (1 - x * y) - (1 - x) * y by ring]
  exact (Commute.all ..).isNilpotent_sub h ((Commute.all ..).isNilpotent_mul_right hx)

lemma pow (hx : Near x) (n : ℕ) : Near (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

end Near

variable (K : Type*) [Field K] [CharZero K] [Algebra K A]
include K

lemma truncLog_map (f : A →+* B) (x : A) (n) :
    f (truncLog x n) = truncLog (f x) n := by
  rw [truncLog, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_pLogTerm _ _ _ (isUnit_natCast_of_algebra K _ j.succ_ne_zero)

lemma Near.nilLog_map (hx : Near x) (f : A →+* B) :
    f (nilLog x) = nilLog (f x) := by
  obtain ⟨n, h⟩ := hx
  rw [nilLog_eq h, truncLog_map K, nilLog_eq (n := n) (by simpa using congrArg f h)]

open Polynomial

private theorem derivative_term (z : A[X]) (n : ℕ) :
    derivative (pLogTerm z n) = (1 - z) ^ n * derivative z := by
  rw [pLogTerm_eq K, map_neg, derivative_smul, derivative_pow, map_sub, derivative_one]
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  rw [zero_sub, map_natCast, Nat.add_sub_cancel, mul_assoc, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ hn, mul_neg, neg_neg]

private theorem derivative_trunc (z : A[X]) (n : ℕ) :
    derivative (truncLog z n) * z = derivative z * (1 - (1 - z) ^ n) := by
  induction n with
  | zero => rw [truncLog, Finset.range_zero, Finset.sum_empty, map_zero, zero_mul, pow_zero, sub_self, mul_zero]
  | succ n ih =>
    rw [show truncLog z (n + 1) = truncLog z n + pLogTerm z n from Finset.sum_range_succ ..,
      map_add, add_mul, ih, derivative_term K, pow_succ]
    ring

private lemma derivative_log {z : A[X]} (hz : Near z) :
    derivative (nilLog z) * z = derivative z := by
  obtain ⟨n, h⟩ := hz
  rw [nilLog_eq h, derivative_trunc K, h, sub_zero, mul_one]

lemma Near.nilLog_mul (hx : Near x) (hy : Near y) :
    nilLog (x * y) = nilLog x + nilLog y := by
  let u := 1 - C (1 - x) * X
  have hu : Near u := by
    rw [Near, show u = _ from rfl, sub_sub_cancel]
    exact (Commute.all ..).isNilpotent_mul_right (IsNilpotent.map hx C)
  have huv := hu.mul (hy.map C)
  have d : derivative (nilLog (u * C y) - nilLog u) = 0 := by
    apply huv.unit.mul_right_cancel
    rw [zero_mul, map_sub, sub_mul, derivative_log K huv, ← mul_assoc, derivative_log K hu]
    rw [derivative_mul, derivative_C, mul_zero, add_zero, sub_self]
  have : IsAddTorsionFree A := ⟨fun {m} hm a b h =>
    (isUnit_natCast_of_algebra K m hm).mul_left_cancel (by simpa [nsmul_eq_mul] using h)⟩
  have h (z : A[X]) (hz : derivative z = 0) : evalRingHom 1 z = evalRingHom 0 z := by
    rw [eq_C_of_derivative_eq_zero hz]
    simp
  have e := h _ d
  simp only [map_sub, huv.nilLog_map K, hu.nilLog_map K, map_mul] at e
  simpa [u, nilLog_one, sub_eq_iff_eq_add'] using e

lemma Near.nilLog_pow (hx : Near x) (n : ℕ) :
    nilLog (x ^ n) = n * nilLog x := by
  induction n with
  | zero => simp [nilLog_one]
  | succ n ih => rw [pow_succ, (hx.pow n).nilLog_mul K hx, ih, Nat.cast_succ, add_mul, one_mul]

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
