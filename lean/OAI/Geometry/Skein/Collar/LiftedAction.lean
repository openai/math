import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.ObjectLifts
import OAI.Geometry.Skein.Collar.EquivariantModel

/-!
The small color equivalence lifts the action of the equivariant model to the geometric envelope.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
open EnhancedSewing
attribute [local instance] DGCat.relativeDK

private def envelopeIso {h : PhaseMode} {x y : Contexts (BoundaryColor h)}
    (e : x.ctx ≅ y.ctx) : x.env ≅ y.env where
  hom := ⟨e.hom, .fromIso _⟩
  inv := ⟨e.inv, .fromIso _⟩
  hom_inv_id := ActiveCat.Hom.ext e.hom_inv_id
  inv_hom_id := ActiveCat.Hom.ext e.inv_hom_id

def smallColorCatalog (h : PhaseMode) : Generators (BoundaryColor h) :=
  Generators.ofColors SmallColor.boundaryColor (fun d => ⟨d.smallColor,
        ⟨envelopeIso (SmallModels.smallIso d)⟩⟩)

def liftAction {h : PhaseMode} (X : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (s : X.Segal) (q : X.AcyclicMatching) : LiftedAction X :=
  LiftedAction.ofUnaryData (smallColorCatalog h)
    (fun x y => (s (Contexts.cuts x y)).1)
    (canLiftUnary_of_surj X (fun _ _ P ar =>
      (q P ((P.block_multiple Set.univ).mp ar)).1))

variable {S : SpatialAlgebra.PhasePair} {R : S.Reflection} (M : EquivariantModel R)

def EquivariantModel.liftedAction (h : PhaseMode) : LiftedAction (M.completedDiagram h) :=
  liftAction (M.completedDiagram h) (M.segalCompleted h) (M.completedAcyclicMatching h)

end

end OAI.Geometry.Skein.Collar
