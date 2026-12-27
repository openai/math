module

public import OAI.NumberTheory.EllipticCurve.Rational.LocalFactors
import OAI.NumberTheory.EllipticCurve.Rational.GloballyMinimal
import OAI.NumberTheory.EllipticCurve.Rational.GoodReduction
import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.PadicTamagawa
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Local factors of a rational elliptic curve

A globally minimal equation determines the local Euler polynomials and the
Tamagawa numbers. Any two changes taking a given equation to a globally
minimal one use scales of the same absolute value.
-/

namespace OAI.NumberTheory.EllipticCurve.Rational

public section

open WeierstrassCurve
open OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation
  (IsMinimalFor HasNonsingularReductionIndex)

/-- Each entry is the index of the nonsingular-reduction subgroup
on some minimal equation at that prime. -/
@[expose] def HasTamagawaNumbers (E : WeierstrassCurve ℚ) (c : Nat.Primes → ℕ) : Prop :=
  ∀ p : Nat.Primes,
    letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
    ∃ M : WeierstrassCurve (PadicInt p), IsMinimalFor M (E.baseChange (Padic p)) ∧
      HasNonsingularReductionIndex M (Padic p) (c p)

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

theorem IsGloballyMinimal.abs_u_eq_one
    (m : IsGloballyMinimal E) (c : VariableChange ℚ) (h : IsGloballyMinimal (c • E)) :
    |(c.u : ℚ)| = 1 := by
  obtain ⟨d, rfl⟩ := exists_integral_lift m h c rfl
  exact abs_unit_intCast d.u

theorem IsGloballyMinimal.abs_u_eq
    (C C' : VariableChange ℚ) (h : IsGloballyMinimal (C • E)) (h' : IsGloballyMinimal (C' • E)) :
    |(C.u : ℚ)| = |(C'.u : ℚ)| := by
  have e := h'.abs_u_eq_one _ (C * C'⁻¹) (by simpa [mul_smul] using h)
  simp only [VariableChange.mul_def, VariableChange.inv_def, Units.val_mul,
    Units.val_inv_eq_inv_val, abs_mul, abs_inv] at e
  exact (div_eq_one_iff_eq (abs_ne_zero.mpr C'.u.ne_zero)).mp (by rwa [div_eq_mul_inv])

theorem localFactorFormulas : LocalFactorFormulas E where
  exists_globallyMinimal := exists_isGloballyMinimal E
  abs_u_eq := IsGloballyMinimal.abs_u_eq E
  atPrime _ _ := by
    unfold baseChange
    exact ArithmeticGeometry.WeierstrassCurve.IntegralEquation.localFactorFormulas_padic _
  finite_support := finite_support_tamagawaNumber E
  tamagawaProduct_pos := tamagawaProduct_pos E

theorem hasTamagawaNumbers_iff {c : Nat.Primes → ℕ} :
    HasTamagawaNumbers E c ↔ c = tamagawaNumber E := by
  constructor
  · intro h
    funext p
    have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
    obtain ⟨M, hM, hi⟩ := h p
    exact hi.unique (((localFactorFormulas E).atPrime p).hasIndex M hM)
  · rintro rfl p
    have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
    have h := (localFactorFormulas E).atPrime p
    obtain ⟨M, hM⟩ := h.exists_minimal
    exact ⟨M, hM, h.hasIndex M hM⟩

end

end OAI.NumberTheory.EllipticCurve.Rational
