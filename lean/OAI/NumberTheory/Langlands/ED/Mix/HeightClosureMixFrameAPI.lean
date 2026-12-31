module

public import OAI.NumberTheory.Langlands.ED.Mix.HeightMixFrameAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Mix.FrameProof
import OAI.NumberTheory.Langlands.ED.Mix.HeightClosureCylinderAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ProvisionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelClosure

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections FundamentalCurve

public theorem frameAPI [Division] [Division.Laws] [PencilExtension.{0}] :
    FrameAPI := by
  let := cylinderAPI
  let := SetupPricesAPI.proof
  let := ProvisionAPI.proof
  let := Arith.BasedTestAPI.proved
  let := Arith.RelAPI.proof
  exact FrameAPI.of_cylinder

end OAI.NumberTheory.Langlands.ED.Mix
