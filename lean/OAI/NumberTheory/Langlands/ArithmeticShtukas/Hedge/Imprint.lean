module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Bond
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Fins
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalMatches
public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.Evaluators

/-!
# Transport of finite-place stabilizers along a bond
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open ArithmeticIntersections Arith FundamentalCurve

variable {B E : Base} [B.Valid] [E.Valid] {r : Reversal B.R E.R}
  {T : Tower B} [T.Valid] {ξ : Back T E} [(turn T ξ).Valid]

/-- Corresponding evaluations have the same stabilizers;
the joint range of finite-place stabilizers with absolute values is unchanged.

Note: Although the compact groups are definitionally equal—the desired comparison!—
these expressions use the respective evaluator/stabilizer packages from the two towers. -/
structure Imprint (h : Bond r T ξ) : Prop where
  stab {p} (e : MotionEval T.K p) (e' : MotionEval (turn T ξ).K p) :
    (h.dual.prime p).Matches e e' → e.stab = e'.stab
  fins_eq [HaveStabilizers] : fins T.K = fins (turn T ξ).K

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
