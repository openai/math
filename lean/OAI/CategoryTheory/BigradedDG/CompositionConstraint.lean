import OAI.Geometry.Skein.OrderedCylinders
import OAI.Geometry.Skein.SpatialAlgebra.BinaryAction

/-!
The joining operation determines the comparison on composable inputs.
-/

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder
  OAI.Geometry.Skein.CylinderReparam OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.LittleDisks

variable {h : PhaseMode} {F : GlobalDiagram h} (s : IsLocal F)
variable {Y : Geometry.Manifold.Collars.OrientedManifold 2}
  {e d : Geometry.Skein.Cylinder.Boundary h Y} {eq : e.tgt = d.src} {g : OrderedPair}

lemma join_unique (a : DecoratedTangle e.signature) (b : DecoratedTangle d.signature)
    {u v : JoinOp eq}
    (i : JoinSpec g u) (j : JoinSpec g v) : u = v := by
  refine Insertion.insertionSample_ext ?_ (pair a b)
    (defect_inj ((i.charge a b).trans (j.charge a b).symm))
  funext slot
  cases slot
  · exact Geometry.Manifold.Collars.OrientedEmbedding.ext_fun (i.placeL.trans j.placeL.symm)
  · exact Geometry.Manifold.Collars.OrientedEmbedding.ext_fun (i.placeR.trans j.placeR.symm)

lemma via_join [IntervalOperations] (a : DecoratedTangle e.signature)
    (b : DecoratedTangle d.signature) :
    s.pair (OrderedStack.join eq g).op = s.pair (joinOp eq g) := by
  have k := join_unique a b (joinSpec eq g) (intervalActions.joinSpec eq g)
  rw [k]
  have aux {X : Bool → Geometry.Manifold.Collars.CollaredPiece 2} {x y : ∀ i, Background h (X i)}
      {Z : Geometry.Manifold.Collars.CollaredPiece 2} {z : Background h Z}
      (u : Insertion x z) (w : x = y) : HEq (s.pair u) (s.pair (reindex u w)) := by cases w; rfl
  exact eq_of_heq (aux _ both_eq_inputs)

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation
