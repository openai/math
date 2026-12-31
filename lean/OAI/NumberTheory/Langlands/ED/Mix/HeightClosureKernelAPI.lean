module

public import OAI.NumberTheory.Langlands.ED.Mix.HeightKernelAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Mix.KernelProof
import OAI.NumberTheory.Langlands.ED.Mix.HeightClosureCylinderAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotMoverAPI

namespace OAI.NumberTheory.Langlands.ED.Mix

open FundamentalCurve

public theorem kernelAPI [Division] [Division.Laws] [PencilExtension.{0}] :
    KernelAPI := by
  let := cylinderAPI
  let := SlotMoverAPI.proved
  exact KernelAPI.of_cylinder

end OAI.NumberTheory.Langlands.ED.Mix
