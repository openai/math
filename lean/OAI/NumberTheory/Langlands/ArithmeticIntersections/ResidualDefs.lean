module

public import OAI.NumberTheory.Langlands.ExplicitArchDefs
public import OAI.NumberTheory.Langlands.PrimeDefs

/-!
# Scalar residual

P1 scalar:residual.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Classical

/-- Scalar residual: the gamma correction to the prime sum, and omitted terms.
In applications `S` will be sparse. -/
def scalarResidual (S : Set Nat.Primes) (t : ℝ) : ℝ :=
  2 * (digammaℝ (1 / 2 + Complex.I * t)).re -
    2 * ∑' m : Nat.Primes × ℕ+,
      if m.1 ∈ S then primeWeight m * Real.cos (t * primeTime m) else 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections
