module

public import OAI.NumberTheory.Langlands.HeightActionAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActionProof
import OAI.NumberTheory.Langlands.ED.Mix.HeightClosureKernelAPI
import OAI.NumberTheory.Langlands.ED.Mix.ExactKernelAPI.ExactKernelProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

open ED

public theorem heightAPI [Division] [Division.Laws] [PencilExtension.{0}] :
    HeightAPI := by
  let := Mix.kernelAPI
  let := Mix.ExactKernelAPI.proved
  let := Arith.Resolutions.proved
  let := Arith.BasedLifts.proved
  let := Arith.BasedTestAPI.proved
  let := Arith.BasedUniqueAPI.proved
  exact WireSys.SubRightAct.apiHeight

end OAI.NumberTheory.Langlands.FundamentalCurve
