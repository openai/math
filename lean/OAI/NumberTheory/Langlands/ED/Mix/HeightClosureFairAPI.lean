module

public import OAI.NumberTheory.Langlands.ED.Mix.FairAPI.FairAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Mix.PairRenewal
import OAI.NumberTheory.Langlands.ED.Mix.HeightClosureCylinderAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelClosure

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections

public theorem fairAPI [Division] [Division.Laws] [PencilExtension.{0}] :
    FairAPI := by
  let := cylinderAPI
  let := Arith.RelAPI.proof
  exact FairAPI.of_cylinder

end OAI.NumberTheory.Langlands.ED.Mix
