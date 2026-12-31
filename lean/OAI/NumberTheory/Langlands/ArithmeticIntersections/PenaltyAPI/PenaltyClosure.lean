module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.Verify
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure

/-! Endpoint of the penalty estimate. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

theorem PenaltyAPI.proved : PenaltyAPI := by
  let := FocusSlopeAPI.proved
  let := Arith.DeviationAPI.proof
  exact { penalty hk _ hw _ hl := hk.verify_penalty hw hl }

end OAI.NumberTheory.Langlands.ArithmeticIntersections
