module

public import OAI.NumberTheory.Langlands.ResolutionResolution
import OAI.NumberTheory.Langlands.CloseResolution
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveFormCompletion.ExistenceClosure

/-! Closure: Resolution theorem -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem Resolutions.proved : Resolutions := by
  let := BasedLifts.proved
  let := ResolutionAPI.proved_false
  let := BasedTestAPI.proved
  let := HaveFormCompletion.proved
  exact resolutions_of_api

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
