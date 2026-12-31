module

public import OAI.NumberTheory.Langlands.GapEvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.GapEval
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope

/-! Closure module for `EvalGapKit`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem EvalGapKit.proved : EvalGapKit := by
  refine ⟨?_⟩
  intro R v e s _ A Y Z
  let := EvalPointKit.proved R
  let := SlopeKit.proved R
  let := TangentAPI.proved
  exact e.point_spGap_of_spRat s (fun _ _ => s.sp_eq_spRat _ _)

end OAI.NumberTheory.Langlands.FundamentalCurve
