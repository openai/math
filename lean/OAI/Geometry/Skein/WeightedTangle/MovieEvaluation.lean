import OAI.Geometry.Skein.SpatialAlgebra.CylinderAlgebraOfDiagram
import OAI.Geometry.Skein.WeightedTangle.DiskComparison
import OAI.Geometry.Skein.WeightedTangle.Movies

/-!
A dense embedding carries traces, insertions and paths of closed terms to a movie evaluation.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open SpatialAlgebra CylinderMovie OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.ArrowMonoid

variable {M N : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {F : GlobalDiagram .bare}
  (w : IsLocal F)
    {s : WeightedTangle.Boundary M} {t : WeightedTangle.Boundary N}

lemma bareTheory_send (f : PhasedTangle.Unary s t) {x y : DecoratedTangle s}
    (u : (actual F s).cohomHom x y) :
    ((bareTheory w).unary f).mapCohomology u = w.cylinderAlgebra.send f u :=
  Morita.toQuasiFunctor_cohomology (toFun (push F f)) x y u

lemma bareTheory_move_closedPath (a b : ObjectFamily (constantColor s P)) (p q : P)
    (u : (actual F s).cohomHom (a.get p) (b.get p)) :
    (w.prismTransport p q a).val * tag (A := actual F s) ((bareTheory w).move a.pp b.pp p q u) =
      tag u * (w.prismTransport p q b).val := by
  obtain ⟨v, rfl⟩ := (stepMap_bij w a b p).surjective u
  rw [bareTheory_move w]
  exact (w.mat_prismTransport s p q).natural (represents_tag v)

lemma bareTheory_transportId_eq_prismTransport (a : ObjectFamily (constantColor s P)) (p q : P) :
    tag ((bareTheory w).transportId a.pp p q) = (w.prismTransport p q a).val := by
  let b := constantObject (a.get p) P
  have e := bareTheory_move_closedPath w b a p q ((actual F s).one (a.get p))
  erw [w.prismTransport_constantObject, Units.val_one, one_mul, tag_one, one_mul] at e
  exact e

lemma bareTheory_transportId_eq_trace {x y : DecoratedTangle s} (j : ObjectPath x y) :
    tag ((bareTheory w).transportId (objectOverPath j).pp 0 1) = tag (w.cylinderAlgebra.trace j) :=
  (bareTheory_transportId_eq_prismTransport w (objectOverPath j) 0 1).trans (w.tag_trace j).symm

namespace DenseEmbedding

variable {A : OrdinaryTheory} {w} (T : DenseEmbedding (bareTheory w) A)

lemma mapArrow_tag {x x' y y' : DecoratedTangle s} {u : (actual F s).cohomHom x y}
    {v : (actual F s).cohomHom x' y'}
    (hx : x = x') (hy : y = y') (e : tag u = tag v) :
    T.mapArrow u = T.mapArrow v := by
  subst x' y'
  rw [tag_inj e]

lemma mapArrow_trace {x y : DecoratedTangle s} (j : ObjectPath x y) :
    T.mapArrow (w.cylinderAlgebra.trace j) = A.transport.transportId
      (ClosedPath.weightZero A.labels (objectOverPath j).pp 0 1) :=
  (T.mapArrow_tag j.start.symm j.finish.symm (bareTheory_transportId_eq_trace w j).symm).trans
    (T.mapArrow_transportId (objectOverPath j).pp 0 1)

lemma mapArrow_send (f : PhasedTangle.Unary t s) (big : NondegenerateInputs (fun _ : Unit => N) M)
    {x y : DecoratedTangle t} (u : (actual F t).cohomHom x y) :
    T.mapArrow (w.cylinderAlgebra.send f u) =
      A.action.applyContext (Term.weightZero A.labels (fun _ => ⟨x⟩) ⟨applyUnary f x⟩ f big)
        (T.mapArrow u) := by
  rw [← bareTheory_send]
  exact (T.push f big u).symm

open TangleCategory Skein

variable [HasMovieOperations] {K : BallOperations}

def movieEvaluation (v : Evaluation K anywhere w.cylinderAlgebra) : MovieEvaluation K A where
  evaluate a := T.mapArrow (v.value trivial a)
  route _ := T.route_mapArrow _
  grade _ := T.grade_mapArrow (v.gr trivial _)
  replays h := congrArg _ ((v.respectsRelations trivial).motion h)
  splice a b := by rw [v.splice]; exact T.mapArrow_mul ..
  trace j := by rw [v.trace]; exact T.mapArrow_trace j
  eval_unary f big a := by rw [v.placeUnary trivial]; exact T.mapArrow_send f big _

end DenseEmbedding

end

end OAI.Geometry.Skein.WeightedTangle
