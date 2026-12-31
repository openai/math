module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Depth

/-!
Pair comparisons at return germs used in the raw definitions, without
building a lattice of cuts in the ultralimit. We take width and length
units exactly as `transfer:germ`, even for scaled samples.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

variable {R : Arith} {P : PrimePlaces R}

/-- Evaluated local gap, divided by `δ_p`. -/
def PPoint.scaledGap (q : PPoint P) {X : R.C} (U V : Sb X) : ℝ :=
  q.evaluation.gap U V / deltaPrime q.1

namespace ReturnGerm

/-- Distance directed from one specialized family to another.
Families here are indexed just by horizon center `n`. -/
def directed (γ : ReturnGerm P) (A : R.Bundle) (b : ℝ) (X Y : ℝ → A.Cut) : ℝ :=
  γ.lim fun i => i.2.scaledGap
    (P.spDepth i.2.1 b A (X i.1))
    (P.spDepth i.2.1 b A (Y i.1))

/-- Scaled length distance at depth `b` in germ units. -/
def distance (γ : ReturnGerm P) (A : R.Bundle) (b : ℝ) (X Y : ℝ → A.Cut) : ℝ :=
  γ.directed A b X Y + γ.directed A b Y X

/-- Projection (to depth `c`) of the local intersection (at depth `b`) is contained
in the specialization of `Z` (as measured in germ units). -/
def Projects (γ : ReturnGerm P) (A : R.Bundle) (b c : ℝ) (X Y Z : ℝ → A.Cut) : Prop :=
  (γ.lim fun i =>
    let p := i.2.1
    i.2.scaledGap
      ((P.projDepth p b c A.obj).push (P.spDepth p b A (X i.1) ⊓ P.spDepth p b A (Y i.1)))
      (P.spDepth p c A (Z i.1))) = 0

end ReturnGerm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
