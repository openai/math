import OAI.CategoryTheory.BigradedDG.Morita.BasepointAlgebra
import OAI.Geometry.ExoticSphere.Charge.LocalizedSquare
import OAI.Geometry.ExoticSphere.Excision.PlacementKernels

/-!
Transfer across a chamber boundary gives a pointed square in either orientation.
-/

/-! ## Crossing the deck at singletons -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare
open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open Skein.SpatialAlgebra CollarSlots Skein.EnhancedSewing Decomposition
open Charge.ExteriorAction OAI.Algebra.BigradedComplex Incidence
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

lemma quasiFunctorClass_mapEnd {x y : ChamberSquare.PointedCategory} (f : x ⟶ y) :
    DerivedBimodule.quasiFunctorClass (mapEnd f) = ((fieldGraph f.right).toEnd _ _
        (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker f)).algebraClass :=
  (PointedFunctor.algebraClass_endAlg f).trans (PointedFunctor.onBasepointEnd_of ..)

abbrev singleton (N : Manifold.Collars.CollaredPiece 2) : Singleton .lifted :=
  ⟨nil .lifted N, emptyTangle⟩

namespace SingletonComparison
open Manifold.Cutting

variable {S : PhasePair} (R : S.Reflection)

abbrev atVacuum (S : PhasePair) (N : Manifold.Collars.CollaredPiece 2) :=
  (ChamberSquare.singleton N).pointedPhasedFiber (S.globalDiagram .lifted)

section Post

variable {M N : Manifold.Collars.CollaredPiece 2}
  (p : Manifold.Collars.OrientedEmbedding M.inside N.inside)

abbrev post : atVacuum S M ⟶ atVacuum S N :=
  (ChamberSquare.singleton M).unary _ (ChamberSquare.singleton N)
    (R.diskAction.emptyBoundaryOps.one _ _ _ p) (R.diskAction.emptyBoundaryOps.unary_empty ..)

lemma post_transfer :
    Transfer (ChamberSquare.singleton M) (ChamberSquare.singleton N) p
      (SingletonComparison.post R p) := by
  have u :=
    unary_transfer (ChamberSquare.singleton M) (ChamberSquare.singleton N) (S.globalDiagram .lifted)
    (R.diskAction.emptyBoundaryOps.one _ _ _ p) (R.diskAction.emptyBoundaryOps.unary_empty ..)
  rw [(R.diskAction.emptyBoundaryOps.unary_supported _ _ _ p).1] at u
  exact u

lemma quasiFunctorClass_post :
    DerivedBimodule.quasiFunctorClass (mapEnd (SingletonComparison.post R p)) =
      (R.diskAction.post .lifted M N p).algebraClass :=
  quasiFunctorClass_mapEnd _

end Post

section Orient
variable (N : Manifold.Collars.CollaredPiece 2) (d : Orientation.Field N.body.inner.domain)

abbrev reorientedCutPiece : Manifold.Collars.CollaredPiece 2 := ⟨_, { N.cell with orientation := d }⟩

def reorientPlace (e : d = N.cell.orientation.neg) :
    Manifold.Collars.OrientedEmbedding N.inside.neg (reorientedCutPiece N d).inside :=
  ⟨_root_.id, by subst d; exact Manifold.Orientation.PreservesOrientation.identity _, Function.injective_id⟩

def reorient (R : S.Reflection) (N : Manifold.Collars.CollaredPiece 2) (d)
    (e : d = N.cell.orientation.neg) :
    atVacuum S N ⟶ opposite.obj (atVacuum S (reorientedCutPiece N d)) := by
  subst d
  exact (ChamberSquare.singleton N).flip (R.mirror .lifted)

variable (e : d = N.cell.orientation.neg)

lemma reorient_oppositeTransfer :
    OppositeTransfer (R.mirror .lifted) (ChamberSquare.singleton N)
      (ChamberSquare.singleton (reorientedCutPiece N d))
      (reorientPlace N d e) (reorient R N d e) := by
  subst d
  exact flip_oppositeTransfer ..

lemma reorient_iso : IsIso (reorient R N d e).right := by
  subst d
  change _root_.CategoryTheory.IsIso ((R.mirror .lifted).rev (nil .lifted N))
  infer_instance

lemma reorient_sewn (s : Sewing R.diskAction) :
    DerivedBimodule.quasiFunctorClass (mapEnd (reorient R N d e)) =
      ((s.orientationReversal (nil .lifted N) d e).functor.toEnd emptyTangle
        (show PhasedTangle (nil .lifted (reorientedCutPiece N d)) from emptyTangle) rfl).algebraClass := by
  subst d
  exact quasiFunctorClass_mapEnd _

private def frame (e : d = N.cell.orientation.neg) :
    CategoryTheory.BigradedDG.Morita.QuasiFunctor (R.diskAction.C (nil .lifted N))
      (R.diskAction.C ((nil .lifted N).orient d)).op (PhasedTangle.orient (s := nil .lifted N) d) :=
  Eq.mp (congrArg (fun b =>
    CategoryTheory.BigradedDG.Morita.QuasiFunctor (R.diskAction.C (nil .lifted N))
      (R.diskAction.C ((nil .lifted N).orient b)).op (PhasedTangle.orient (s := nil .lifted N) b)) e.symm)
    (R.diskAction.rev (nil .lifted N))

private lemma reorient_frame :
    DerivedBimodule.quasiFunctorClass (mapEnd (reorient R N d e)) =
      ((frame R N d e).toEnd emptyTangle
        (show PhasedTangle (nil .lifted (reorientedCutPiece N d)) from emptyTangle) rfl).algebraClass := by
  subst d
  exact quasiFunctorClass_mapEnd _

end Orient

section Unrev
variable (N : Manifold.Collars.CollaredPiece 2)

abbrev reverseOpposite : atVacuum S N.neg ⟶ opposite.obj (atVacuum S N) :=
  reorient R N.neg _ N.cell.orientation.neg_neg.symm

lemma quasiFunctorClass_reverseOpposite :
    DerivedBimodule.quasiFunctorClass (mapEnd (reverseOpposite R N)) =
      (invVac R.diskAction N).algebraClass :=
  reorient_frame R N.neg _ _

end Unrev

variable (r : HeightSplitting)

abbrev pos := ChamberSquare.singleton r.Y.withoutBoundary

abbrev neg := ChamberSquare.singleton (reorientedCutPiece r.Y.withoutBoundary r.east.outward)

abbrev view : (pos r).pointedPhasedFiber (S.globalDiagram .lifted) ⟶
    opposite.obj ((neg r).pointedPhasedFiber (S.globalDiagram .lifted)) :=
  reorient R r.Y.withoutBoundary _ r.opposite

lemma quasiFunctorClass_view {K : Skein.BallOperations} {Q : FilmEvaluation K R.diskAction}
    (s : Detection.SewnEvaluation Q) :
    DerivedBimodule.quasiFunctorClass (mapEnd (view R r)) = (viewVac s r).algebraClass :=
  reorient_sewn R r.Y.withoutBoundary _ _ s.sewing

abbrev viewDerivedIso :
    DerivedIso ((pos r).pointedPhasedFiber (S.globalDiagram .lifted))
      (opposite.obj ((neg r).pointedPhasedFiber (S.globalDiagram .lifted))) :=
  have : IsIso (view R r).right := reorient_iso ..
  certify (f := view R r) (WeakEq.iso (view R r).right).1

lemma view_oppositeTransfer {p} (hp : p.f = _root_.id) :
    OppositeTransfer (R.mirror .lifted) (pos r) (neg r) p (view R r) :=
  have h : p = reorientPlace r.Y.withoutBoundary _ r.opposite :=
    Manifold.Collars.OrientedEmbedding.ext_fun hp
  h ▸ reorient_oppositeTransfer R r.Y.withoutBoundary _ _

abbrev source (m : AnnularWords.Models) := ChamberSquare.singleton m.torus.cylinder

abbrev outerBoundary := ChamberSquare.singleton (slotChamber r)

variable {r} {P : SeamDecomposition r} {m : AnnularWords.Models} (v : SlotEmbedding m P) (i : Slot)

abbrev slot :
    (source m).pointedPhasedFiber (S.globalDiagram .lifted) ⟶ opposite.obj ((outerBoundary r).pointedPhasedFiber
        (S.globalDiagram .lifted)) :=
  SingletonComparison.post R (v.site i) ≫ reverseOpposite R (slotChamber r)

lemma quasiFunctorClass_slot :
    DerivedBimodule.quasiFunctorClass (mapEnd (slot R v i)) =
      (v.τ R.diskAction i).algebraClass := by
  rw [slot, mapEnd_comp, DerivedBimodule.quasiFunctorClass_comp, quasiFunctorClass_post, quasiFunctorClass_reverseOpposite]
  rfl

lemma slot_oppositeTransfer {p} (hp : p.f = (v.site i).f) :
    OppositeTransfer (R.mirror .lifted) (source m) (outerBoundary r) p (slot R v i) := by
  have h : p = (v.site i).neg.comp
      (reorientPlace (slotChamber r).neg _ (slotChamber r).cell.orientation.neg_neg.symm) :=
    Manifold.Collars.OrientedEmbedding.ext_fun hp
  subst p
  exact (post_transfer R (v.site i)).comp_opposite (reorient_oppositeTransfer R
      (slotChamber r).neg _ _)

end SingletonComparison
end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare
open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open Skein.SpatialAlgebra CollarSlots Skein.EnhancedSewing Decomposition SingletonComparison
open Charge.ExteriorAction OAI.CategoryTheory.BigradedDG.Morita.Pointed
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {S : PhasePair}

structure BoundarySquare (S : PhasePair) (r : HeightSplitting) where
  pointedSquare : PointedSquare
  labelT : DerivedIso ((outerBoundary r).pointedPhasedFiber (S.globalDiagram .lifted)) pointedSquare.T
  labelZ : DerivedIso ((neg r).pointedPhasedFiber (S.globalDiagram .lifted)) pointedSquare.Z

namespace BoundarySquare

variable (R : S.Reflection) {r : HeightSplitting} (b : BoundarySquare S r)

abbrev oppositeSquare := b.pointedSquare.algebraSquare.op

abbrev oppositeLabelT :
    DerivedIso (opposite.obj ((outerBoundary r).pointedPhasedFiber (S.globalDiagram .lifted)))
      b.pointedSquare.op.T :=
  DerivedIso.opposite b.labelT

abbrev oppositeLabelZ :
    DerivedIso ((pos r).pointedPhasedFiber (S.globalDiagram .lifted)) b.pointedSquare.op.Z :=
  viewDerivedIso R r ≪≫ DerivedIso.opposite b.labelZ

def boundaryMap : BoundaryMap R.diskAction r where
  north := arrowDiagram b.oppositeSquare.north
  south := arrowDiagram b.oppositeSquare.south
  map := ho b.oppositeSquare.nullaryOp
  viaT := DerivedBimodule.quasiFunctorClass b.oppositeLabelT.hom
  viaZ := DerivedBimodule.quasiFunctorClass (b.oppositeLabelZ R).hom
  isoT := DerivedBimodule.quasiFunctorClass_iso _
  isoZ := DerivedBimodule.quasiFunctorClass_iso _

lemma viaT :
    (b.boundaryMap R).viaT = DerivedBimodule.quasiFunctorClass (DerivedHom.opp b.labelT.hom) := rfl

lemma viaZ {K : Skein.BallOperations} {Q : FilmEvaluation K R.diskAction}
    (s : Detection.SewnEvaluation Q) :
    (b.boundaryMap R).viaZ =
      (viewVac s r).algebraClass ≫ₜ DerivedBimodule.quasiFunctorClass
        (DerivedHom.opp b.labelZ.hom) := by
  change DerivedBimodule.quasiFunctorClass (mapEnd (view R r) ≫ DerivedHom.opp b.labelZ.hom) = _
  rw [DerivedBimodule.quasiFunctorClass_comp, quasiFunctorClass_view R r s]

open OAI.Algebra.BigradedComplex Incidence
variable {P : SeamDecomposition r} {m : AnnularWords.Models} (v : SlotEmbedding m P)

lemma slotRaw (i : Slot) :
    (b.boundaryMap R).slotRaw v i = DerivedBimodule.quasiFunctorClass (mapEnd (slot R v i) ≫
        DerivedHom.opp b.labelT.hom) := by
  rw [DerivedBimodule.quasiFunctorClass_comp, quasiFunctorClass_slot]
  rfl

theorem receive {a : PointedSquare} {i j} (h : SquareEquivalence a b.pointedSquare.op i j)
    (sea : DerivedMap ((pos r).pointedPhasedFiber (S.globalDiagram .lifted)) a.Z)
    (tube : Slot → DerivedMap ((source m).pointedPhasedFiber (S.globalDiagram .lifted)) a.T)
    (hs : sea ≫ j.hom = mapEnd (view R r) ≫ DerivedHom.opp b.labelZ.hom)
    (ht : ∀ l, tube l ≫ i.hom = mapEnd (slot R v l) ≫ DerivedHom.opp b.labelT.hom) :
    ∃ r' : DerivedBimodule.ArrowIso (ho a.algebraSquare.nullaryOp) (b.boundaryMap R).map,
      DerivedBimodule.quasiFunctorClass (sea ≫ hoEval (1 : Fin 2) r'.right.hom) =
        (b.boundaryMap R).viaZ ∧
      ∀ l, DerivedBimodule.quasiFunctorClass (tube l ≫ hoEval (1 : Fin 2) r'.left.hom) =
        (b.boundaryMap R).slotRaw v l := by

  have H := h.induced_comparison
  erw [b.pointedSquare.algebraSquare_op] at H
  obtain ⟨r', e, d⟩ := H
  refine ⟨r', ?_, fun l => ?_⟩
  · erw [d, hs]
    rfl
  · erw [e, ht l, b.slotRaw]

end BoundarySquare
end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere
