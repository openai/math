module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalLaw
public import OAI.NumberTheory.Langlands.TFun.Coeff

/-!
# Arithmetic comparison property
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

/-- Comparison conclusions for one (all-based rich) arithmetic system.

* tilt rank (positive part minus kernel positive part) gives a compatible
  law on coherents;
* evaluated rank gives a realizable law on local torsion (including evaluation-positive lengths);
* externality of all generic coefficients over neutral ones.

For escaped generic coefficients in limits, see separately the
`(T.nGenT.seq s.gT).External` predicate for `s : Map T L`.
-/
structure Comparison (R : Arith) [NeutralTensor R] : Prop where
  tilt : R.TiltComparison
  eval : R.EvalComparison
  external : R.nGenT.External

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
