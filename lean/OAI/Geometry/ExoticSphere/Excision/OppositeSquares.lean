import OAI.CategoryTheory.DG.BeckChevalley.Cancellation
import OAI.CategoryTheory.DG.DGCat.OppositeEquivalences
import OAI.CategoryTheory.DG.SeamRigidity
import OAI.Geometry.ExoticSphere.Excision.PointedSquares

/-!
We formulate Beck–Chevalley conditions for a pointed square and its opposite.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberSquare

open OAI.CategoryTheory.DG _root_.CategoryTheory

abbrev PointedSquare.BiBC (p : PointedSquare) :=
  TwoSidedBeckChevalley p.north.right p.west.right p.east.right p.south.right

variable {p q : PointedSquare}

lemma PointedSquare.BiBC.rev (h : p.BiBC) : p.op.BiBC :=
  ⟨h.snd.toOpp, h.fst.toOpp⟩

private lemma underlying_congr {x y : PointedCategory} {f g : x ⟶ y} (e : f = g) :
    f.right = g.right := by
  cases e; rfl

lemma MoritaSquareMap.biBC (f : MoritaSquareMap p q) : p.BiBC ↔ q.BiBC :=
  have u := BeckChevalley.morita_iff p.base q.base
    f.moritaTopLeft f.moritaTopRight f.moritaBottomLeft f.moritaBottomRight
      (underlying_congr f.north) (underlying_congr f.west) (underlying_congr f.east)
      (underlying_congr f.south)
  have v := BeckChevalley.morita_iff p.base.flip q.base.flip
    f.moritaTopLeft f.moritaBottomLeft f.moritaTopRight f.moritaBottomRight
      (underlying_congr f.west) (underlying_congr f.north) (underlying_congr f.south)
      (underlying_congr f.east)
  ⟨fun h => ⟨u.mp h.fst, v.mp h.snd⟩, fun h => ⟨u.mpr h.fst, v.mpr h.snd⟩⟩

lemma SquareEquivalence.biBC {i j} (r : SquareEquivalence p q i j) : p.BiBC ↔ q.BiBC := by
  induction r with
  | step f => exact f.biBC
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

theorem derivesOpposite : DerivesOpposite := DGCat.homotopicalOppMorita

end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere
