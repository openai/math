module

public import OAI.NumberTheory.Langlands.Arch.ExactParInd.Exact
import OAI.NumberTheory.Langlands.Arch.DetectionClosure
import OAI.NumberTheory.Langlands.Arch.StagesDetection
import OAI.RepresentationTheory.Langlands.CellClosure
import OAI.RepresentationTheory.Langlands.TowerClosure

/-!
# Whittaker nonvanishing for induced maps (closure)
-/

namespace OAI.NumberTheory.Langlands.Arch

open RepresentationTheory.Langlands

public theorem exactParInd : ExactParInd :=
  @exactParInd_proof hasArchCell hasArchTower collar principalDetect

end OAI.NumberTheory.Langlands.Arch
