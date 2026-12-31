module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay.ReplayCompare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlattenAPI.FlattenClosure
import OAI.CategoryTheory.Langlands.TensorResolveClosure
import OAI.NumberTheory.Langlands.TensorFactorAPI.FactorClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-! # LimitRetAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

public theorem LimitRetAPI.proved : LimitRetAPI := by
  have : TensorFactorAPI.{0} := TensorFactorAPI.proved
  have := tensorResolveAPI
  have := LimitsAPI.proved
  have := FlattenAPI.proved
  exact Replay.limitRetAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
