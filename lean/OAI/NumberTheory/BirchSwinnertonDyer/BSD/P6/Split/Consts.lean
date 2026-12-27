module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
Rational quantities appearing in the cyclotomic-unit
explicit reciprocity computation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split

/-- The archimedean L-value ratio, with sign. Here `d` tells
whether to use the Gaussian character. Intended at t ≥ 2 of matching parity. -/
def archValue (d : Bool) (t : ℕ) : ℚ :=
  if d then
    -((Polynomial.bernoulli t).eval (1/4) -
        (Polynomial.bernoulli t).eval (3/4)) / (2 * t.factorial)
  else -(bernoulli t / t.factorial)

/-- Same after removing the Euler factor at p. -/
def pValue (p : Nat.Primes) (d : Bool) (t : ℕ) : ℚ :=
  (1 - ((if d then ZMod.χ₄ p.val else 1 : ℤ) : ℚ) * ((p.val : ℚ)^t)⁻¹) * archValue d t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
