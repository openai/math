module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample

/-!
Depth `b` means the interval `[-b * δ_p, 0]`. Operations at this depth are
namespaced under `PrimePlaces`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

/-- Left endpoint for depth `b`. -/
def depthLo (p : Nat.Primes) (b : ℝ) : ℝ := - (b * deltaPrime p)

namespace PrimePlaces

variable {R : Arith} (P : PrimePlaces R)

/-- Reduction in depth `b`. -/
abbrev reduceDepth (p : Nat.Primes) (b : ℝ) : AF R.C R.C :=
  P.reduce p (depthLo p b) 0

/-- Specialize in depth `b`. -/
abbrev spDepth (p : Nat.Primes) (b : ℝ) (A : R.Bundle) :
    A.Cut → Sb (P.reduceDepth p b A.obj) :=
  P.sp p (depthLo p b) 0 A

/-- Projection to lesser depth. -/
abbrev projDepth (p : Nat.Primes) (b c : ℝ) (X : R.C) :
    Mor (P.reduceDepth p b X) (P.reduceDepth p c X) :=
  (P.place p).slide (depthLo p b) 0 (depthLo p c) 0 X

end PrimePlaces

namespace PPoint

variable {R : Arith} {P : PrimePlaces R}

/-- Evaluation at `q`. -/
abbrev evaluation (q : PPoint P) : (P.place q.1).Eval := q.2

end PPoint

end OAI.NumberTheory.Langlands.ArithmeticIntersections
