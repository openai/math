import OAI.Geometry.ExoticSphere.Decomposition.FullSewing
import OAI.Geometry.ExoticSphere.Excision.OppositeSquares
import OAI.Geometry.Skein.SeamAction.ExcisionLaws

/-!
Base change for the individual cuts gives the two comparisons for the restricted sewing diagram.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Decomposition.Seams.Sewing
open _root_.CategoryTheory OAI.CategoryTheory.DG Excision.ChamberSquare
open Skein.SpatialAlgebra Skein.EnhancedSewing Decomposition Skein.Collar SlotAction
  SlotAction.GluingSquare

variable {S : PhasePair} {R : S.Reflection} (M : EquivariantModel R)
variable {h : PhaseMode}

def UniversalBaseChange (D : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :=
  ∀ (Y : Manifold.Collars.OrientedManifold 2) (r : SeamData h Y), (r.pointedSquare D).BiBC

lemma universalBaseChange {D : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    [BarGluing.HasBarGluing]
    (H : Skein.SeamAction.ExcisionLaws D) : UniversalBaseChange D :=
  fun _ r => H.bc r.cutFamily ⟨r.i, r.j, fun _ => r.meets⟩ r.markedSeam.x r.markedSeam.y

theorem restricted_baseChange {D} (Q : Comparison (S.globalDiagram h) D)
    (sun : CoverGeneratedLocal (labelledDiagram (S.globalDiagram h))) (t : UniversalBaseChange D)
      (b : Bool) :
    TwoSidedBeckChevalley (toSlots (M.restrictedDiagram Sewing.restrictedDecomposition h) b)
      (toVertices (M.restrictedDiagram Sewing.restrictedDecomposition h) b)
      (fromSlots (M.restrictedDiagram Sewing.restrictedDecomposition h) b)
        (fromVertices (M.restrictedDiagram Sewing.restrictedDecomposition h) b) :=
  (SquareComparison.squareEquivalence (SeamData.ofSpan h (span b)) M derivesOpposite sun Q
      (restrictedDiagram b)).biBC.mpr
    ((t _ _).rev)

end Decomposition.Seams.Sewing

end

end OAI.Geometry.ExoticSphere
