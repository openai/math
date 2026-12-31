module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Calibration.SampleProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

/-! # SampleAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem SampleAPI.proved : SampleAPI := by
  have := GoodModelAPI.proved
  have := EvalSimplex.proved
  exact ⟨PlaceBridge.Calibration.has_sample⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
