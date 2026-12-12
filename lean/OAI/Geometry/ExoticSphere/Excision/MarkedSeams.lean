import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.CategoryTheory.DG.SeamRigidity
import OAI.Geometry.ExoticSphere.Excision.PointedSquares

/-!
The two labels at a marked seam give nullary operations and a pointed square.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare
open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SplitSeam

structure MarkedSeam (d : SplitSeam.{0}) where
  p : d.Node
  i : d.West
  j : d.East
  joinableMarks : d.canJoin i j
  x : d.WestMark i p
  y : d.EastMark j p

namespace MarkedSeam

variable {d : SplitSeam.{0}} (s : MarkedSeam d)

abbrev atA := SplitSeam.entry s.p

abbrev atL := SplitSeam.insertKey (.west s.x)

abbrev atT := SplitSeam.insertKey (.east s.y)

abbrev north := eastAct s.p s.y

abbrev west := westAct s.x s.p

abbrev east := westJoin s.x s.joinableMarks

abbrev south := eastJoin s.y s.joinableMarks

abbrev atZ := s.atT ≫ s.east

lemma comm : s.north ≫ s.east = s.west ≫ s.south := by
  apply ActiveCat.Hom.ext; apply SplitSeam.ext_arrow; intro i
  obtain rfl : i = (0 : Fin 1) := Fin.eq_zero i
  rfl

lemma toT : s.atA ≫ s.north = s.atT := by
  apply ActiveCat.Hom.ext; apply SplitSeam.ext_arrow; intro i
  obtain rfl : i = (0 : Fin 1) := Fin.eq_zero i
  rfl

lemma toL : s.atA ≫ s.west = s.atL := by
  apply ActiveCat.Hom.ext; apply SplitSeam.ext_arrow; intro i
  obtain rfl : i = (0 : Fin 1) := Fin.eq_zero i
  rfl

lemma toZ : s.atL ≫ s.south = s.atZ := by
  rw [←toL, assoc, ←comm, ←assoc, toT]

variable (F : SplitDiagram (TermContext d.Slot) DGCat)

abbrev NullaryOp (x : TermContext d.Slot) := ActiveCat.mk ctx⟦⟧ ⟶ ActiveCat.mk x

variable {x y : TermContext d.Slot}

abbrev pt (a : NullaryOp x) : PointedCategory :=
  pointedCategory (F.obj x) (F.nullaryObject (inferInstanceAs (IsEmpty (Fin 0))) a.underlying)

abbrev inducedArrow (a : NullaryOp x) (b : NullaryOp y) (f : ActiveCat.mk x ⟶ ActiveCat.mk y)
    (e : a ≫ f = b) :
    pt F a ⟶ pt F b :=
  pointedMap _ _ (F.act f)
    (e ▸ (F.nullaryObject_comp _ a.underlying f.active).symm)

def pointedSquare : PointedSquare where
  A := pt F s.atA
  T := pt F s.atT
  L := pt F s.atL
  Z := pt F s.atZ
  north := inducedArrow F _ _ _ s.toT
  west := inducedArrow F _ _ _ s.toL
  east := inducedArrow F _ _ _ rfl
  south := inducedArrow F _ _ _ s.toZ
  comm := by
    apply Under.UnderMorphism.ext
    change F.act _ ≫ F.act _ = F.act _ ≫ F.act _
    rw [←F.act_comp, ←F.act_comp, s.comm]

end MarkedSeam
end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere
