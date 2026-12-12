import OAI.CategoryTheory.BigradedDG.Morita.OppositeAlgebras
import OAI.CategoryTheory.BigradedDG.Morita.PointedCategories
import OAI.CategoryTheory.DG.DerivedBimodule.Strictification

/-!
Commuting squares of pointed derived maps transport endomorphisms and pass to opposite categories.
-/

/-! ## Pointed comparisons -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG

abbrev PointedCategory := Under (𝟙_ DGCat)

abbrev pointedCategory (S : DGCat) (a : S.Obj) : PointedCategory :=
  Under.mk (DGCat.point a)

abbrev endAlgebra (s : PointedCategory) : CategoryTheory.BigradedDG.Morita.DGAlgebra :=
  CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.obj s

abbrev DerivedMap (s t : PointedCategory) := DerivedHom (endAlgebra s) (endAlgebra t)

abbrev DerivedIso (s t : PointedCategory) := Ho.of (endAlgebra s) ≅ Ho.of (endAlgebra t)

abbrev opposite : PointedCategory ⥤ PointedCategory := UnderUnit.mapFunctor DGCat.opp

variable {s t u : PointedCategory}

abbrev mapEnd (f : s ⟶ t) : DerivedMap s t :=
  ho (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map f)

lemma mapEnd_id (s : PointedCategory) : mapEnd (𝟙 s) = 𝟙 _ := by
  rw [mapEnd, CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map_id, ho_id]

@[reassoc] lemma mapEnd_comp (f : s ⟶ t) (g : t ⟶ u) :
    mapEnd (f ≫ g) = mapEnd f ≫ mapEnd g := by unfold mapEnd; rw [Functor.map_comp,ho_comp]

abbrev certify {f : s ⟶ t} (h : DGCat.QuasiFullyFaithful f.right) : DerivedIso s t :=
  WeakEq.isoHo (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg_we h)

lemma certify_hom {f : s ⟶ t} (h : DGCat.QuasiFullyFaithful f.right) :
    (certify h).hom = mapEnd f := rfl

abbrev pointedMap (s t : PointedCategory) (f : s.right ⟶ t.right)
    (h : f.obj (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker s) =
        CategoryTheory.BigradedDG.Morita.DGAlgebra.marker t) : s ⟶ t :=
  Under.homMk f (DGCat.unit_ext h)

private lemma opp_on {A B : DGCat} (f : A ⟶ B) {x : A.Obj} {y : B.Obj} (h : f.obj x = y) :
    DGCat.on (DGCat.opp.map f) (a := x) (b := x) h h = DGCat.on f h h := by
  cases h; rfl

lemma opp_opposite (f : s ⟶ t) :
    CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map (opposite.map f) =
      CategoryTheory.BigradedDG.Morita.DGAlgebra.opp.map
      (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map f) :=
  CategoryTheory.BigradedDG.Morita.DGAlgebra.asChain.map_injective <| opp_on f.right (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker f)

lemma opp_mapEnd (f : s ⟶ t) :
    mapEnd (opposite.map f) = DerivedHom.opp (mapEnd f) := by
  rw [mapEnd, mapEnd, opp_opposite, DerivedHom.opp_ho]

abbrev DerivedIso.opposite (e : DerivedIso s t) : DerivedIso (opposite.obj s) (opposite.obj t) :=
  CategoryTheory.BigradedDG.Morita.DGAlgebra.derives_opp.lift.mapIso e

lemma DerivedIso.opposite_hom (e : DerivedIso s t) :
    (DerivedIso.opposite e).hom = DerivedHom.opp e.hom := rfl

lemma DerivedIso.opposite_trans (e : DerivedIso s t) (d : DerivedIso t u) :
    DerivedIso.opposite (e ≪≫ d) = DerivedIso.opposite e ≪≫ DerivedIso.opposite d := by
  ext; rw [Iso.trans_hom, DerivedIso.opposite_hom, DerivedIso.opposite_hom, DerivedIso.opposite_hom, Iso.trans_hom, DerivedHom.opp_comp]

end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG

structure PointedSquare where
  A : PointedCategory
  T : PointedCategory
  L : PointedCategory
  Z : PointedCategory
  north : A ⟶ T
  east : T ⟶ Z
  west : A ⟶ L
  south : L ⟶ Z
  comm : north ≫ east = west ≫ south

structure SquareMap (p q : PointedSquare) where
  A : p.A ⟶ q.A
  T : p.T ⟶ q.T
  L : p.L ⟶ q.L
  Z : p.Z ⟶ q.Z
  north : p.north ≫ T = A ≫ q.north
  south : p.south ≫ Z = L ≫ q.south
  east : p.east ≫ Z = T ≫ q.east
  west : p.west ≫ L = A ≫ q.west

/-- Square on vacuum algebras. -/
@[ext] structure AlgebraSquare (a t l z : CategoryTheory.BigradedDG.Morita.DGAlgebra) where
  north : a ⟶ t
  east : t ⟶ z
  west : a ⟶ l
  south : l ⟶ z
  comm : north ≫ east = west ≫ south

namespace AlgebraSquare

variable {a t l z : CategoryTheory.BigradedDG.Morita.DGAlgebra} (e : AlgebraSquare a t l z)

abbrev nullaryOp : arrowDiagram e.north ⟶ arrowDiagram e.south :=
  ArrowDiagram.homMk e.west e.east e.comm

abbrev op : AlgebraSquare a.op t.op l.op z.op :=
  ⟨_, _, _, _, ((CommSq.mk e.comm).map CategoryTheory.BigradedDG.Morita.DGAlgebra.opp).w⟩

end AlgebraSquare

namespace PointedSquare

variable (p : PointedSquare)

lemma base : CommSq p.north.right p.west.right p.east.right p.south.right :=
  ⟨congrArg (fun f => f.right) p.comm⟩

abbrev algebraSquare :
    AlgebraSquare (endAlgebra p.A) (endAlgebra p.T) (endAlgebra p.L) (endAlgebra p.Z) :=
  ⟨_, _, _, _, ((CommSq.mk p.comm).map CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg).w⟩

abbrev op : PointedSquare :=
  ⟨_, _, _, _, _, _, _, _, ((CommSq.mk p.comm).map opposite).w⟩

theorem algebraSquare_op : p.op.algebraSquare = p.algebraSquare.op := by
  exact AlgebraSquare.ext (opp_opposite _) (opp_opposite _) (opp_opposite _) (opp_opposite _)

end PointedSquare

namespace SquareMap
variable {p q : PointedSquare} (f : SquareMap p q)

abbrev op : SquareMap p.op q.op where
  A := opposite.map f.A
  T := opposite.map f.T
  L := opposite.map f.L
  Z := opposite.map f.Z
  north := ((CommSq.mk f.north).map opposite).w
  south := ((CommSq.mk f.south).map opposite).w
  east := ((CommSq.mk f.east).map opposite).w
  west := ((CommSq.mk f.west).map opposite).w

abbrev head : arrowDiagram p.algebraSquare.north ⟶ arrowDiagram q.algebraSquare.north :=
  ArrowDiagram.homMk _ _ ((CommSq.mk f.north).map
      CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg).w

abbrev foot : arrowDiagram p.algebraSquare.south ⟶ arrowDiagram q.algebraSquare.south :=
  ArrowDiagram.homMk _ _ ((CommSq.mk f.south).map
      CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg).w

lemma comm : p.algebraSquare.nullaryOp ≫ f.foot = f.head ≫ q.algebraSquare.nullaryOp := by
  apply NatTrans.ext
  funext i
  fin_cases i
  · exact ((CommSq.mk f.west).map CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg).w
  · exact ((CommSq.mk f.east).map CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg).w

end SquareMap
end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere

/-! ## Square transport -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG

structure MoritaSquareMap (p q : PointedSquare) extends SquareMap p q where
  moritaTopLeft : DGCat.MoritaEquivalence A.right
  moritaTopRight : DGCat.MoritaEquivalence T.right
  moritaBottomLeft : DGCat.MoritaEquivalence L.right
  moritaBottomRight : DGCat.MoritaEquivalence Z.right

inductive SquareEquivalence : (p q : PointedSquare) → DerivedIso p.T q.T → DerivedIso p.Z q.Z → Prop
  | step {p q} (f : MoritaSquareMap p q) : SquareEquivalence p q (certify (f := f.T) f.moritaTopRight.1) (certify (f := f.Z) f.moritaBottomRight.1)
  | symm {p q i j} : SquareEquivalence p q i j → SquareEquivalence q p i.symm j.symm
  | trans {p q r i j k l} :
      SquareEquivalence p q i j → SquareEquivalence q r k l → SquareEquivalence p r (i ≪≫ k) (j ≪≫ l)

variable {p q : PointedSquare} {i : DerivedIso p.T q.T} {j : DerivedIso p.Z q.Z}

abbrev DerivesOpposite := Homotopical DGCat.opp

namespace MoritaSquareMap

variable (f : MoritaSquareMap p q)

abbrev op (h : DerivesOpposite) : MoritaSquareMap p.op q.op where
  toSquareMap := f.toSquareMap.op
  moritaTopLeft := h f.moritaTopLeft
  moritaTopRight := h f.moritaTopRight
  moritaBottomLeft := h f.moritaBottomLeft
  moritaBottomRight := h f.moritaBottomRight

lemma top_eqv : WeakEq f.head := by
  intro i
  fin_cases i
  · exact CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg_we f.moritaTopLeft.1
  · exact CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg_we f.moritaTopRight.1

lemma bottom_eqv : WeakEq f.foot := by
  intro i
  fin_cases i
  · exact CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg_we f.moritaBottomLeft.1
  · exact CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg_we f.moritaBottomRight.1

abbrev oppositeMap :
    DerivedBimodule.ArrowIso (ho p.algebraSquare.nullaryOp) (ho q.algebraSquare.nullaryOp) :=
  ⟨f.top_eqv.isoHo, f.bottom_eqv.isoHo, by
    rw [WeakEq.isoHo_hom, WeakEq.isoHo_hom, ←ho_comp, ←ho_comp, f.comm]⟩

end MoritaSquareMap

lemma SquareEquivalence.op (h : DerivesOpposite) (r : SquareEquivalence p q i j) :
    SquareEquivalence p.op q.op (DerivedIso.opposite i) (DerivedIso.opposite j) := by
  induction r with
  | step f =>
    convert SquareEquivalence.step (f.op h) using 1
    · ext; exact (opp_mapEnd f.T).symm
    · ext; exact (opp_mapEnd f.Z).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' =>
    rw [DerivedIso.opposite_trans, DerivedIso.opposite_trans]
    exact ih.trans ih'

private lemma seen_inv {x y : ArrowDiagram CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (e : Ho.of x ≅ Ho.of y)
    (d : Ho.of (x.obj 1) ≅ Ho.of (y.obj 1)) (u : hoEval 1 e.hom = d.hom) :
    hoEval 1 e.inv = d.inv := by
  rw [←cancel_epi d.hom, Iso.hom_inv_id, ←u, ←HoAction.comp, Iso.hom_inv_id, HoAction.id]

lemma SquareEquivalence.induced_comparison (r : SquareEquivalence p q i j) :
    ∃ s : DerivedBimodule.ArrowIso (ho p.algebraSquare.nullaryOp) (ho q.algebraSquare.nullaryOp),
      hoEval 1 s.left.hom = i.hom ∧ hoEval 1 s.right.hom = j.hom := by
  induction r with
  | step f => exact ⟨f.oppositeMap, hoEval_ho f.head 1, hoEval_ho f.foot 1⟩
  | symm _ ih =>
    obtain ⟨s, a, b⟩ := ih
    exact ⟨s.symm, seen_inv _ _ a, seen_inv _ _ b⟩
  | trans _ _ ih ih' =>
    obtain ⟨s, a, b⟩ := ih
    obtain ⟨t, c, d⟩ := ih'
    exact ⟨s.trans t,
      ((hoEval 1).comp _ _).trans (congrArg₂ (· ≫ ·) a c),
      ((hoEval 1).comp _ _).trans (congrArg₂ (· ≫ ·) b d)⟩

end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere
