module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.LocalFactors

open OAI.ArithmeticGeometry.WeierstrassCurve

@[expose] public noncomputable section

open WeierstrassCurve

namespace OAI.NumberTheory.EllipticCurve.Rational

variable (E : WeierstrassCurve ℚ)

/-- The equation is integral over ℤ and minimal over every ℤₚ. -/
def IsGloballyMinimal : Prop :=
  E.IsIntegral ℤ ∧ ∀ (p : ℕ) [Fact p.Prime], (E.baseChange (Padic p)).IsMinimal (PadicInt p)

/-- The index of the subgroup of points with nonsingular reduction
on a minimal equation at $p$. -/
def tamagawaNumber (p : Nat.Primes) : ℕ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  IntegralEquation.tamagawaNumber (PadicInt p) (E.baseChange (Padic p))

def tamagawaProduct : ℕ := ∏ᶠ p : Nat.Primes, tamagawaNumber E p

structure LocalFactorFormulas : Prop where
  exists_globallyMinimal : ∃ C : VariableChange ℚ, IsGloballyMinimal (C • E)
  abs_u_eq : ∀ C C' : VariableChange ℚ,
    IsGloballyMinimal (C • E) → IsGloballyMinimal (C' • E) → |(C.u : ℚ)| = |(C'.u : ℚ)|
  atPrime : ∀ (p : ℕ) [Fact p.Prime],
    IntegralEquation.LocalFactorFormulas (PadicInt p) (E.baseChange (Padic p))
  finite_support : {p | tamagawaNumber E p ≠ 1}.Finite
  tamagawaProduct_pos : 0 < tamagawaProduct E

end OAI.NumberTheory.EllipticCurve.Rational

end
