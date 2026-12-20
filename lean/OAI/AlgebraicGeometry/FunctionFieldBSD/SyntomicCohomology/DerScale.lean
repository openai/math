module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.DerPower
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas

/-!
# Scaling formula for the p-th power of a derivation

A variant of the Hochschild formula: if `D` restricts along a ring
map to `aE`, the p-th power restricts to
`a^p E^p + (D^[p-1] a) E`.

We prove a little more: given any sequence `x` with `D xᵢ = a xᵢ₊₁`,
one has `D^[p] x₀ = a^p xₚ + (D^[p−1] a) x₁`.
For this, adjoin `z` with `D z = -a`. Consider the formal Taylor
expression truncated at degree p−1:
`y = x₀ + z x₁ + z² x₂/2 + …`.
By telescoping `D y` is a single term divisible by `z^(p−1)`.
This determines `D^[p] y` at z=0. Comparing with the derivation rule
for `D^[p]` gives the result.
-/

public section

namespace Derivation

open Function

variable {R S : Type*} [CommRing R] [CommRing S]
  (D : Derivation ℤ R R) (f : R →+* S)
  {a z : R}

lemma iterate_pow_mul_at_zero (hz : f z = 0) (n : ℕ) (b : R) :
    f (D^[n] (z^n * b)) = n.factorial * f (D z)^n * f b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    have : D (z^(n+1) * b) = z^n * (z * D b + (n+1) * D z * b) := by
      simp only [leibniz, leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add,
        Nat.cast_one]
      ring
    rw [iterate_succ_apply, this, ih]
    simp only [map_add, map_mul, _root_.map_natCast, map_one, hz, Nat.factorial,
      Nat.cast_mul, Nat.cast_succ]
    ring

private lemma telescope (hz : f z = 0) (hd : D z = -a)
    (x : ℕ → R) (hx : ∀ i, D (x i) = a * x (i+1))
    (E : Derivation ℤ R R) {n : ℕ} (hn : 1 ≤ n) :
    ∃ y, D y = z^n * (a * x (n+1)) ∧
      f (E y) = n.factorial * f (E (x 0) + x 1 * E z) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨x 0 + z * x 1, ?_, ?_⟩
    · rw [map_add, leibniz, hd, hx, hx, smul_eq_mul, smul_eq_mul, Nat.zero_add]
      ring
    · simp [hz]
  | succ n hn ih =>
    obtain ⟨y,dy,ey⟩ := ih
    refine ⟨(n+1) • y + z^(n+1) * x (n+1), ?_, ?_⟩
    · rw [map_add, map_nsmul, dy, leibniz, hx, leibniz_pow, hd]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      ring
    · rw [map_add, map_nsmul, map_add, map_nsmul, ey, leibniz, leibniz_pow]
      simp [hz, show n ≠ 0 by omega, Nat.factorial_succ, mul_assoc]

variable {p : ℕ} [Fact p.Prime]

private lemma telescope_end (hp : (p : R) = 0)
    (hz : f z = 0) (hd : D z = -a)
    (x : ℕ → R) (hx : ∀ i, D (x i) = a * x (i+1)) :
    f (D^[p] (x 0)) = f (a^p * x p + D^[p-1] a * x 1) := by
  cases subsingleton_or_nontrivial S
  · exact Subsingleton.elim ..
  have hs : (p : S) = 0 := by rw [← _root_.map_natCast f, hp, map_zero]
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hs
  have h2 := (Fact.out (p := p.Prime)).two_le
  have en : p-1+1 = p := by omega
  obtain ⟨y,dy,ey⟩ := telescope D f hz hd x hx (D.frobIter p hp)
    (show 1 ≤ p-1 by omega)
  have Ez : D.frobIter p hp z = -(D^[p-1] a) := by
    rw [frobIter_apply]
    conv_lhs => rw [← en, iterate_succ_apply, hd, iterate_map_neg]
  have Ey : D.frobIter p hp y = D^[p-1] (z^(p-1) * (a * x p)) := by
    rw [frobIter_apply]
    conv_lhs => rw [← en, iterate_succ_apply, dy, en]
  have sign : (-f a)^(p-1) * f a = (f a)^p := by
    apply neg_injective
    rw [← mul_neg, ← pow_succ, en]
    exact map_neg (frobenius S p) (f a)
  have unit : IsUnit ((p-1).factorial : S) :=
    IsUnit.natCast_factorial_of_isNilpotent (p := p) (by rw [hs]; exact IsNilpotent.zero) (by omega)
  rw [Ey, iterate_pow_mul_at_zero D f hz, hd, Ez, map_neg, map_mul,
      mul_assoc, ← mul_assoc ((-f a) ^ _), sign,
      ← map_pow, ← map_mul, frobIter_apply, mul_neg, ← sub_eq_add_neg, map_sub] at ey
  rw [map_add, mul_comm _ (x 1)]
  exact sub_eq_iff_eq_add.mp (unit.mul_right_inj.mp ey.symm)

open Polynomial in
lemma iterate_prime_chain (hp : (p : R) = 0)
    (x : ℕ → R) (hx : ∀ i, D (x i) = a * x (i+1)) :
    D^[p] (x 0) = a^p * x p + D^[p-1] a * x 1 := by
  let : Differential R := ⟨D⟩
  let E := Differential.implicitDeriv (-C a)
  have e (r) : E (C r) = C (D r) := Differential.implicitDeriv_C _ _
  have em (n) (r) : E^[n] (C r) = C (D^[n] r) :=
    (Semiconj.iterate_right (fun r => (e r).symm) n r).symm
  have h := telescope_end E Polynomial.constantCoeff
    (show (p : R[X]) = 0 by rw [← _root_.map_natCast C, hp, map_zero])
    (by simp) (show E X = -C a from Differential.implicitDeriv_X _)
    (fun n => C (x n)) (fun i => (e _).trans (by rw [hx, map_mul]))
  erw [em, em] at h
  simp only [map_add, map_mul, map_pow] at h
  simpa using h

lemma iterate_prime_scale (hp : (p : R) = 0) (i : S →+* R)
    (E : Derivation ℤ S S) (scale : ∀ x, D (i x) = a * i (E x)) (x : S) :
    D^[p] (i x) = a^p * i (E^[p] x) + D^[p-1] a * i (E x) :=
  iterate_prime_chain D hp (fun n => i (E^[n] x))
    (fun n => by rw [scale, iterate_succ_apply'])

lemma iterate_prime_unit (hp : (p : R) = 0) (u : Rˣ) :
    (u⁻¹ : Rˣ) * D^[p] u = ((u⁻¹ : Rˣ) * D u)^p + D^[p-1] ((u⁻¹ : Rˣ) * D u) := by
  let b := (u⁻¹ : Rˣ) * D u
  have h : D^[p] u = b^p * u + D^[p-1] b * u :=
    iterate_prime_chain D hp (fun _ => u) (fun _ => by rw [mul_comm]; exact
      (Units.mul_inv_cancel_left ..).symm)
  rw [h, ← add_mul, mul_comm _ (u : R), Units.inv_mul_cancel_left]

end Derivation
