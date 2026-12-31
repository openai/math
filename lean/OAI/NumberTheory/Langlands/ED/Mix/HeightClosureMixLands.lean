module

public import OAI.NumberTheory.Langlands.ED.Mix.HeightMixLands
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Mix.LandsProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelClosure

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections

public theorem landsAPI [Division] [Division.Laws] [PencilExtension.{0}] :
    LandsAPI := by
  let := Arith.RelAPI.proof
  exact LandsAPI.of_rel

end OAI.NumberTheory.Langlands.ED.Mix
