import OAI.Geometry.Skein.CutFamilies
import OAI.Geometry.Skein.CuttingWindows
import OAI.Geometry.Skein.SeamGrammar.Stacking

/-!
The elementary placements induce the prescribed actions on the two pieces and their union.
-/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily Collar SeamGrammar

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SplitSeam
variable {d : SplitSeam.{0}} {i : d.West} {j : d.East}

namespace IncidenceData

theorem tap_direct (R : IncidenceData h Y d) (p : d.Node) (a : d.canJoin i j) :
    (R.placementSystem.placement (ElementaryLayouts.direct p a)).format =
      (R.cutting a).join (R.eye p) := by
  apply Placement.ext
  · apply eq_univ_of_forall
    intro i
    obtain ⟨k, hk⟩ := (TermContext.active_iff _).mp (join p a).active i
    obtain rfl := Subsingleton.elim (α := Fin 1) k 0
    exact hk
  intro i hi _
  change Fin 2 at i
  fin_cases i
  · refine (R.placementSystem.embedding_matches ((ElementaryLayouts.direct p a).edgeLayout
          (0 : Fin 2) hi)).unique
      (q' := (R.cutting a).sideEmbedding false) ?_
    exact ⟨fun x => (R.corePointL a x).symm,
        fun _ => (R.cutting a).insert_slot false, fun _ z => nomatch z.1⟩
  · refine (R.placementSystem.embedding_matches ((ElementaryLayouts.direct p a).edgeLayout
          (1 : Fin 2) hi)).unique
      (q' := (R.cutting a).sideEmbedding true) ?_
    exact ⟨fun x => (R.corePointR a x).symm,
        fun _ => (R.cutting a).insert_slot true, fun _ z => nomatch z.1⟩

end IncidenceData

namespace CutAction

theorem map_enterZ (R : CutAction h Y d) (p : d.Node) (a : d.canJoin i j) :
    R.rename.functor.map (join p a).underlying =
      termArrow (x := ctx⟦(R.west i).west (R.eye p), (R.east j).east (R.eye p)⟧)
        (c := (R.cutting a).wholeContext h) ((R.cutting a).join (R.eye p)).erase := by
  rw [R.rename.map_to_one, ← R.tap_direct]
  exact congrArg termArrow (R.placementSystem.interpret_schedule R.values
      (ElementaryLayouts.direct p a))

end CutAction

end

end OAI.Geometry.Skein.SeamAction
