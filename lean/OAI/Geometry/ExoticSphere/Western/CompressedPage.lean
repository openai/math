import OAI.Geometry.ExoticSphere.Decomposition.CompressedPages
import OAI.Geometry.ExoticSphere.Excision.ChamberSewing
import OAI.Geometry.ExoticSphere.Excision.PlacementActions
import OAI.Geometry.ExoticSphere.Western.VacuumComparison

/-!
Restricting to the generating corner constructs the marked compressed western page.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western

def compressedPage :
    Cap.BalancedPair Excision.phaseLift.phased Excision.chamberSewing.gluing Decomposition.compressedPages :=
  (Compression.compressedVacuum (Excision.Pasting.sewingModel.sewingAction .lifted)
      Decomposition.compressedPages).compressionData (Excision.Phase.placementAction .lifted)

end Western

end

end OAI.Geometry.ExoticSphere
