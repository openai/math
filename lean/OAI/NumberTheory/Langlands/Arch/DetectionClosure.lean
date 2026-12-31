module

public import OAI.NumberTheory.Langlands.Arch.Detection
import OAI.NumberTheory.Langlands.Arch.CollarProof
import OAI.NumberTheory.Langlands.Arch.Rect.Total
import OAI.NumberTheory.Langlands.Arch.DetectionProof
import OAI.RepresentationTheory.Langlands.CellClosure
import OAI.RepresentationTheory.Langlands.RecurClosure

namespace OAI.NumberTheory.Langlands.Arch

open RepresentationTheory.Langlands

public theorem collar : Collar := @collar_proof hasArchCell

public theorem principalDetect : PrincipalDetect := by
  have := hasArchCell
  have := hasArchRecur
  have := collar
  have := Rect.stepBoundary_proof
  exact principalDetect_of_step

end OAI.NumberTheory.Langlands.Arch
