module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Betti normalization of roots
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

theorem exists_qbarComplex_of_integral (z : ℂ) (hz : IsIntegral ℚ z) :
    ∃ x, qbarComplex x = z := by
  let := qbarComplex.toRingHom.toAlgebra
  apply IntermediateField.mem_bot (F := AlgebraicClosure ℚ) |>.mp
  rw [← (algebraicClosure (AlgebraicClosure ℚ) ℂ).eq_bot_of_isAlgClosed_of_isAlgebraic]
  exact mem_algebraicClosure_iff'.mpr hz.tower_top

section Root

open Complex (I exp)

private theorem bettiRoot_exists (n : ℕ) :
    ∃ x, qbarComplex x = exp (2 * Real.pi * I / n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, by simp⟩
  apply exists_qbarComplex_of_integral
  apply IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
  rw [(Complex.isPrimitiveRoot_exp _ hn).pow_eq_one]
  exact isIntegral_one

/-- Betti-normalized primitive root (default 1 for n=0). -/
def bettiRoot (n : ℕ) : AlgebraicClosure ℚ := (bettiRoot_exists n).choose

theorem bettiRoot_complex (n : ℕ) :
    qbarComplex (bettiRoot n) = exp (2 * Real.pi * I / n) :=
  (bettiRoot_exists n).choose_spec

theorem bettiRoot_primitive {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (bettiRoot n) n := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ (show Function.Injective qbarComplex from qbarComplex.injective)
  rw [bettiRoot_complex]
  exact Complex.isPrimitiveRoot_exp n hn

@[simp] lemma bettiRoot_one : bettiRoot 1 = 1 := by
  simpa only [pow_one] using (bettiRoot_primitive one_ne_zero).pow_eq_one

lemma bettiRoot_mul_pow (m n : ℕ) (hn : n ≠ 0) :
    bettiRoot (m*n) ^ n = bettiRoot m := by
  apply (show Function.Injective qbarComplex from qbarComplex.injective)
  rw [map_pow, bettiRoot_complex, bettiRoot_complex, ← Complex.exp_nat_mul, Nat.cast_mul]
  rw [div_mul_eq_div_div, mul_div_cancel₀ _ (by exact_mod_cast hn)]

end Root

section Positive

private theorem bettiPosPow_exists (p : Nat.Primes) (r : ℚ≥0) :
    ∃ x, qbarComplex x = (((p : ℕ) : ℝ) ^ (r : ℝ) : ℝ) := by
  apply exists_qbarComplex_of_integral
  apply IsIntegral.of_pow r.den_pos
  rw [← Complex.ofReal_pow, ← Real.rpow_mul_natCast (by positivity),
    show (r : ℝ) * r.den = r.num by exact_mod_cast r.mul_den_eq_num,
    Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
  exact ((isIntegral_natCast (R := ℤ) _).pow _).tower_top

/-- Betti-normalized rational power of p (positive real). -/
def bettiPosPow (p : Nat.Primes) (r : ℚ≥0) : AlgebraicClosure ℚ :=
  (bettiPosPow_exists p r).choose

lemma bettiPosPow_complex (p : Nat.Primes) (r : ℚ≥0) :
    qbarComplex (bettiPosPow p r) = (((p : ℕ) : ℝ) ^ (r : ℝ) : ℝ) :=
  (bettiPosPow_exists p r).choose_spec

lemma bettiPosPow_add (p : Nat.Primes) (r s : ℚ≥0) :
    bettiPosPow p (r+s) = bettiPosPow p r * bettiPosPow p s := by
  apply (show Function.Injective qbarComplex from qbarComplex.injective)
  simp only [bettiPosPow_complex, map_mul, NNRat.cast_add,
    Real.rpow_add (by exact_mod_cast p.2.pos : (0:ℝ) < (p : ℕ)), Complex.ofReal_mul]

lemma bettiPosPow_natCast (p : Nat.Primes) (n : ℕ) :
    bettiPosPow p n = ((p : ℕ) : AlgebraicClosure ℚ)^n := by
  apply (show Function.Injective qbarComplex from qbarComplex.injective)
  simp [bettiPosPow_complex]

end Positive

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
