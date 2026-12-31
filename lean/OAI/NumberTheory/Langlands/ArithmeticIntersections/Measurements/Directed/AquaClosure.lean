module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ExtractionAPI.Extraction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Extract
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairClosure
import OAI.NumberTheory.Langlands.SingularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSingularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwistClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RealizationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RecoveryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ScrollClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CellClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor

/-! # Aqua closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Arith

public theorem extractionAPI : ExtractionAPI := by
  have := pairAPI.{0}
  have := realizationAPI
  have := LimitsAPI.proved
  have := GoodModelAPI.proved
  have := PlaceBridgeAPI.proved
  have := RecoveryAPI.proved
  have := pairTwistAPI
  have := EvalSimplex.proved
  have slope := SlopeTensor.proved
  exact @Spindle.extract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
