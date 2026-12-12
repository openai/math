import OAI.Geometry.ExoticSphere.Decomposition.RestrictedSewing
import OAI.Geometry.ExoticSphere.Excision.BoundarySquares
import OAI.Geometry.ExoticSphere.Excision.SeamSquares

/-!
The full separator diagram realizes the slot embeddings in the boundary comparison.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Decomposition.Seams.Sewing.FullCut
open _root_.CategoryTheory OAI.CategoryTheory.DG Excision.ChamberSquare
open Skein.SpatialAlgebra Skein.EnhancedSewing Skein.Collar SlotAction

variable (rd : BoundaryCuts heightSplitting.polygon)

abbrev passage := SeamData.ofSpan .lifted rd.pair

variable {S : PhasePair} {R : S.Reflection} (M : EquivariantModel R)
variable (tn : DerivesOpposite) (sun : CoverGeneratedLocal (labelledDiagram
      (S.globalDiagram .lifted)))

variable {D} (Q : Comparison (S.globalDiagram .lifted) D)

abbrev boundarySquare : BoundarySquare S heightSplitting :=
  ⟨(passage rd).pointedSquare D, (passage rd).labelIsoT Q, (passage rd).labelIsoZ Q⟩

abbrev boundaryDiagram (R : S.Reflection) :
    Charge.ExteriorAction.BoundaryMap R.diskAction heightSplitting :=
  (boundarySquare rd Q).boundaryMap R

include tn sun in
theorem compatibleDiagrams (v : Charge.ExteriorAction.SlotEmbedding AnnularWords.models
      decomposition) :
    Nonempty (VacuumCompatibility (M.realization Sewing.restrictedDecomposition .lifted) v
        (boundaryDiagram rd Q R)) := by
  obtain ⟨a, b, c⟩ := (boundarySquare rd Q).receive R v
    (SquareComparison.squareEquivalence (passage rd) M tn sun Q (fullDiagram rd))
    (M.realization Sewing.restrictedDecomposition .lifted).ambientIdentification (M.realization Sewing.restrictedDecomposition .lifted).slotLabel
    (SquareComparison.onZ (passage rd) M tn sun Q (fullDiagram rd)
      (SingletonComparison.view_oppositeTransfer R heightSplitting rfl))
    (fun s => SquareComparison.onT (passage rd) M tn sun Q (fullDiagram rd) s
      (SingletonComparison.slot_oppositeTransfer R v s (fullDiagram_placement rd v s)))
  exact ⟨⟨a, b, c⟩⟩

end Decomposition.Seams.Sewing.FullCut

end

end OAI.Geometry.ExoticSphere
