module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CleanSystem

/-!
# The polynomial defining the cover
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Clean

open Polynomial

structure Data where
  E : IntermediateField ℚ ℂ
  [fd : FiniteDimensional ℚ E]
  N : ℕ
  large : 4 ≤ N
  even : Even N

namespace Data

attribute [scoped instance] fd

variable (D : Data)

lemma pos : 0 < D.N := lt_of_lt_of_le (by decide) D.large
lemma pred_pos : 1 < D.N - 1 := by have := D.large; omega

section

variable {R S : Type*} [CommRing R] [CommRing S]

def f (t : R) := t ^ (D.N - 1) * (t - 1)

def f' (t : R) := t ^ (D.N - 2) * (D.N * t - (D.N - 1 : R))

lemma map_f (g : R →+* S) (t : R) : g (D.f t) = D.f (g t) := by simp [f]

lemma map_f' (g : R →+* S) (t : R) : g (D.f' t) = D.f' (g t) := by simp [f']

lemma f_zero : D.f (0 : R) = 0 := by
  have a := D.pred_pos
  rw [f, zero_pow (by omega), zero_mul]

lemma f_one : D.f (1 : R) = 0 := by simp [f]

def p (x : R) : R[X] := D.f X - C x

lemma eval_p (x t : R) : (D.p x).eval t = D.f t - x := by simp [p,f]

lemma derivative_p (x : R) : derivative (D.p x) = D.f' X := by
  have := D.large
  rw [p, f, f', map_sub, derivative_C, sub_zero, derivative_mul,
    derivative_X_pow, Nat.cast_sub D.pos, Nat.cast_one, map_sub, map_natCast, map_one,
    map_sub, derivative_X, derivative_one, Nat.sub_sub, ← show 2 = 1+1 from rfl]
  rw [show (X : R[X]) ^ (D.N - 1) = X ^ (D.N - 2) * X by rw [← pow_succ]; congr 1; omega]
  ring

lemma eval_derivative_p (x t : R) : (derivative (D.p x)).eval t = D.f' t := by
  simp [derivative_p, f']

lemma degree_f [Nontrivial R] : (D.f (X : R[X])).natDegree = D.N := by
  rw [f, ← map_one (C (R := R)), (monic_X_pow _).natDegree_mul (monic_X_sub_C _),
    natDegree_X_pow, natDegree_X_sub_C, Nat.sub_add_cancel D.pos]

lemma monic [Nontrivial R] (x : R) : (D.p x).Monic := by
  apply Monic.sub_of_left
  · rw [f, ← map_one (C (R := R))]
    exact (monic_X_pow _).mul (monic_X_sub_C _)
  · apply degree_lt_degree
    rw [natDegree_C, degree_f]
    exact D.pos

lemma degree [Nontrivial R] (x : R) : (D.p x).natDegree = D.N := by
  rw [p, natDegree_sub_C, degree_f]

end

/-- Critical point. -/
def d : ℚ := (D.N - 1 : ℚ) / D.N

/-- Critical value. -/
def c : ℚ := D.f D.d

/-- Rational value where we will have a trivial quotient. -/
def b : ℚ := D.f 2

lemma d_bounds : 0 < D.d ∧ D.d < 1 := by
  have h : 4 ≤ (D.N : ℚ) := by exact_mod_cast D.large
  have hp : 0 < (D.N : ℚ) := by linarith
  rw [d, div_lt_one hp]
  exact ⟨div_pos (by linarith) hp, by linarith⟩

lemma c_neg : D.c < 0 :=
  mul_neg_of_pos_of_neg (pow_pos D.d_bounds.1 _) (sub_neg.mpr D.d_bounds.2)

lemma b_pos : 0 < D.b := mul_pos (pow_pos (by norm_num) _) (by norm_num)

lemma ne : D.b ≠ D.c := (D.c_neg.trans D.b_pos).ne'

lemma f_d : D.f (D.d : ℂ) = D.c := (D.map_f (algebraMap ℚ ℂ) D.d).symm

lemma f_two : D.f (2 : ℂ) = D.b := by simp [b,f]

lemma N_ne : (D.N : ℂ) ≠ 0 := by exact_mod_cast D.pos.ne'

lemma Nd : (D.N : ℂ) * D.d = (D.N : ℂ) - 1 := by
  simp [d]
  rw [mul_comm, div_mul_cancel₀ _ D.N_ne]

lemma f'_ne (t : ℂ) (h : D.f t ≠ 0) (g : D.f t ≠ D.c) : D.f' t ≠ 0 := by
  have z : t ≠ 0 := by rintro rfl; exact h D.f_zero
  have u : t ≠ D.d := by rintro rfl; exact g D.f_d
  rw [f', ← D.Nd, ← mul_sub]
  exact mul_ne_zero (pow_ne_zero _ z) (mul_ne_zero D.N_ne (sub_ne_zero.mpr u))

end Data
end Clean
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
