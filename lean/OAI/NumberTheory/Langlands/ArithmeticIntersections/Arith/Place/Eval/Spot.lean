module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile

/-!
# Depth and window ranks

At an ambient evaluation: Definitions fc:stack:strict,
fc:stack:valuation and Corollary fc:stack:reduced of Paper 2.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} {v : Place R} (e : v.Eval)
variable (A B : R.Bundle) (f : Mor A.gen B.gen)

/-- Graph projects onto source modulo length zero on every window.
Here we test equivalently on the cokernel. -/
structure Strict : Prop where
  rat : A.Rat B f
  loss : e.loss (A.domain B f).quot = 0

/-- Having depth at least `t`. -/
def Depth (t : ℝ) : Prop := e.Strict A (B.shift v (-t)) f

/-- Supremum. -/
def depth : EReal := ⨆ t : ℝ, ⨆ (_ : e.Depth A B f t), (t : EReal)

/-- Normalized length of the image after reduction. -/
def reducedRank {X : R.C} (U : Sb X) (s : ℝ) : ℝ :=
  if 0 < s then (e.trace X s - e.trace U.quot s) / s
  else e.slope X 0 - e.slope U.quot 0

/-- Normalized rank of a map in a window of duration `s` (at nonpositive
duration we take the right limit at zero). For strict arrows. -/
def q : ℝ → ℝ := e.reducedRank (A.im B f)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
