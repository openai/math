module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong

/-!
# Absolute slope deviations

Lightweight computations with mean and absolute deviation, defined
directly from degree transforms. Their analytically useful properties are
for the metric hypotheses `Coherent` etc; there the three functions
are the integrals of positive part, negative part and absolute value
respectively about the strike.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith} (A : R.Bundle)

/-- Mean slope, or 0 for zero rank. -/
def avg : ℝ := A.deg / A.rank

/-- Positive-part integral at a strike, total units. -/
def dPlus (x : ℝ) : ℝ := (A.tiltSup [] x).toReal

/-- Negative-part integral at a strike, total units. -/
def dNeg (x : ℝ) : ℝ := A.dPlus x - (A.deg - x * A.rank)

/-- Absolute deviation from the strike, total units. -/
def dAbs (x : ℝ) : ℝ := A.dPlus x + A.dNeg x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
