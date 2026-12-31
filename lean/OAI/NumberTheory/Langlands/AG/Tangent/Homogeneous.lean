module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.Defs

import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Complete homogeneous symmetric sums

Elementary identities for the monic relation argument.
-/

public section

namespace OAI.NumberTheory.Langlands.AG.Tangent

open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

private noncomputable def geo (x : R) : PowerSeries R := mk fun k => x^k

private noncomputable def series (A : Multiset R) := (A.map geo).prod

/-- Complete homogeneous symmetric sum. -/
noncomputable def ch (k : ℕ) (A : Multiset R) : R := coeff k (series A)

variable (k : ℕ) (A : Multiset R) (x y : R)

private lemma geo_rec : geo x = 1 + C x * (X * geo x) := by
  ext (_|n)
  · simp [geo]
  · simp [geo, coeff_C_mul, pow_succ']

private lemma series_rec :
    series (x ::ₘ A) = series A + C x * (X * series (x ::ₘ A)) := by
  simp only [series, Multiset.map_cons, Multiset.prod_cons]
  nth_rw 1 [geo_rec]
  rw [add_mul, one_mul, mul_assoc, mul_assoc]

@[simp] lemma ch_zero : ch 0 A = 1 := by
  induction A using Multiset.induction_on with
  | empty => simp [ch, series]
  | cons a A ih =>
    unfold ch at *
    rw [series_rec]
    simpa using ih

@[simp] lemma ch_empty : ch (k+1) (0 : Multiset R) = 0 := by
  simp [ch, series]

lemma ch_cons : ch (k+1) (x ::ₘ A) = ch (k+1) A + x * ch k (x ::ₘ A) := by
  unfold ch
  nth_rw 1 [series_rec]
  simp

lemma ch_diff : ch (k+1) (x ::ₘ A) - ch (k+1) (y ::ₘ A) =
    (x - y) * ch k (x ::ₘ y ::ₘ A) := by
  have h := ch_cons k (x ::ₘ A) y
  rw [Multiset.cons_swap] at h
  linear_combination (ch_cons k (y ::ₘ A) x) - h

lemma ch_rec_pair : ch (k+2) (x ::ₘ y ::ₘ A) =
    ch (k+2) A + (x + y) * ch (k+1) (x ::ₘ y ::ₘ A) - x * y * ch k (x ::ₘ y ::ₘ A) := by
  linear_combination ch_cons (k+1) (y ::ₘ A) x + ch_cons (k+1) A y
    - y * ch_cons k (y ::ₘ A) x

lemma ch_one_cons : ch 1 (x ::ₘ A) = ch 1 A + x := by
  simp [ch_cons]

lemma ch_exchange {x y u v : R} (h : x + y = u + v) (h' : x * y = u * v) :
    ch k (x ::ₘ y ::ₘ A) = ch k (u ::ₘ v ::ₘ A) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [ch_one_cons]
    linear_combination h
  | more k h1 h2 =>
    rw [ch_rec_pair, ch_rec_pair k A u v, h1, h2, h, h']

lemma map_ch (f : R →+* S) :
    f (ch k A) = ch k (A.map f) := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    induction A using Multiset.induction_on with
    | empty => simp
    | cons a A he =>
      rw [ch_cons, map_add, map_mul, ih, he, Multiset.map_cons, ch_cons]

lemma ch_scale : ch k (A.map (x * ·)) = x ^ k * ch k A := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    induction A using Multiset.induction_on with
    | empty => simp
    | cons a A he =>
      rw [Multiset.map_cons, ch_cons, he, ← Multiset.map_cons, ih, ch_cons k A, pow_succ]
      ring

lemma ch_singleton : ch k ({x} : Multiset R) = x ^ k := by
  simp [ch, series, geo]

lemma ch_pair :
    ch k (x ::ₘ ({y} : Multiset R)) =
      ∑ i ∈ Finset.range (k+1), x ^ i * y ^ (k - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ch_cons, ch_singleton, ih, Finset.mul_sum, Finset.sum_range_succ' _ (k+1), add_comm]
    simp [pow_succ', mul_assoc]

end OAI.NumberTheory.Langlands.AG.Tangent
