module

public import OAI.NumberTheory.Langlands.PointEval
import OAI.NumberTheory.Langlands.PointRows
import OAI.NumberTheory.Langlands.IsSylv.SylvProof
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor

/-! Closure module for `EvalPointKit`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem EvalPointKit.proved (R : Arith) : EvalPointKit R := by
  let : HasWireRealizations.{0} := HasWireRealizations.proved
  let := SlopeTensor.proved R
  exact rowsEval R

end OAI.NumberTheory.Langlands.FundamentalCurve
