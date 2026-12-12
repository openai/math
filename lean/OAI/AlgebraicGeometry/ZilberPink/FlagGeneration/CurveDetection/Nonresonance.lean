module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Meridian
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic separation, by Cayley–Hamilton
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Polynomial Groups
open scoped Kronecker

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {N : ℕ}

private lemma plus_unit (B : Matrix n n ℚ) (h : ∃ r : ℕ, N = 2^r)
    (k : Fintype.card n < N) : IsUnit (B ^ N + 1) := by
  have i : Irreducible ((X : ℚ[X]) ^ N + 1) := by
    obtain ⟨r,rfl⟩ := h
    have i := cyclotomic.irreducible_rat (show 0 < 2^(r+1) by positivity)
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ] at i
    simpa [add_comm] using i
  have cop : IsCoprime (X ^ N + 1) B.charpoly := by
    rw [i.coprime_iff_not_dvd]
    intro d
    have l := natDegree_le_of_dvd d B.charpoly_monic.ne_zero
    rw [B.charpoly_natDegree_eq_dim, natDegree_add_eq_left_of_natDegree_lt (by simp; omega),
      natDegree_X_pow] at l
    exact k.not_ge l
  obtain ⟨a,b,e⟩ := cop
  have t := congrArg (aeval B) e
  rw [map_add,map_mul,map_mul,B.aeval_self_charpoly,mul_zero,add_zero,
    map_add,map_one,map_pow,aeval_X] at t
  exact .of_mul_eq_one_right _ t

lemma nonresonance {P : GL n ℂ} {Q : GL m ℂ}
    (r : ∃ B, GeneralLinearGroup.map (algebraMap ℚ ℂ) B = P)
    (h : ∃ s : ℕ, N = 2^s) (k : Fintype.card n < N)
    (minus : Q.val ^ N = -1) :
    IsUnit ((glTens (P,Q)).val - 1) := by
  have u : IsUnit (P.val ^ N + 1) := by
    obtain ⟨B,rfl⟩ := r
    have v := (plus_unit B.val h k).map (algebraMap ℚ ℂ).mapMatrix
    rw [map_add,map_pow,map_one] at v
    exact v
  have e : (glTens (P,Q)).val ^ N - 1 = - ((P.val ^ N + 1) ⊗ₖ (1 : Matrix m m ℂ)) := by
    rw [← Units.val_pow_eq_pow_val,← map_pow,show (P,Q)^N = (P^N,Q^N) from rfl,glTens_val,
      Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,minus,add_kronecker,
      one_kronecker_one]
    ext i j; simp; ring
  obtain ⟨w,rw'⟩ := (Matrix.IsUnit.kronecker u (isUnit_one (M := Matrix m m ℂ))).neg
  refine IsUnit.of_mul_eq_one ((∑ i ∈ Finset.range N, (glTens (P,Q)).val ^ i) * (w⁻¹).val) ?_
  rw [← mul_assoc,mul_geom_sum,e,← rw',Units.mul_inv]

lemma nonresonance_one {P : GL n ℂ} {Q : GL m ℂ}
    (e : P = 1) (u : IsUnit (Q.val - 1)) :
    IsUnit ((glTens (P,Q)).val - 1) := by
  rw [e,glTens_val,Units.val_one]
  convert Matrix.IsUnit.kronecker (isUnit_one (M := Matrix n n ℂ)) u using 1
  rw [← one_kronecker_one]
  ext i j; exact (mul_sub _ _ _).symm
