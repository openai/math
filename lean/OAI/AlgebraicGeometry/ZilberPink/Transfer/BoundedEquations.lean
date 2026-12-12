module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink.Tile

/-- Bounded degree and coefficients. -/
def Cheap {ι : Type} (n : ℕ) (p : MvPolynomial ι ℤ) : Prop :=
  p.totalDegree ≤ n ∧ ∀ d, (p.coeff d).natAbs ≤ n

def zeros {ι : Type} (P : Set (MvPolynomial ι ℤ)) : Set (ι → ℂ) :=
  {x | ∀ p ∈ P, MvPolynomial.aeval x p = 0}

end OAI.AlgebraicGeometry.ZilberPink.Tile
