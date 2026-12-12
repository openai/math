import OAI.Geometry.Skein.BallDiagrams
import OAI.Geometry.Skein.CylinderMovie.MovieOperations

/-!
Graded evaluation assigns values to marked movies and transports the assigned values across
orientation reversal.
-/

namespace OAI.Geometry.Skein.CylinderMovie

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open BallGerm PhasedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG EnhancedSewing Skein

variable {K : BallOperations} {h : PhaseMode} {s t u : PhasedSite h}
variable {x y z : EnhancedSewing.PhasedTangle s}

/-- Movie with wire endpoints. -/
abbrev WireMovie (K : BallOperations) (x y : EnhancedSewing.PhasedTangle s) :=
  Movie K (decoratedTangle x) (decoratedTangle y)

variable [HasMovieOperations]

abbrev mapWire (e : UnaryOp s t) (a : WireMovie K x y) : WireMovie K (e.obj x) (e.obj y) :=
  placeUnary (phasedUnary e) a

abbrev pairWire {i j : EnhancedSewing.PhasedTangle t} (e : BinaryOp s t u) (a : WireMovie K x y)
    (b : WireMovie K i j) :
    WireMovie K (e.obj x i) (e.obj y j) :=
  placeBinary (phasedBinary e) a b

abbrev reflectWire (a : WireMovie K x y) : WireMovie K y.minus x.minus :=
  mirror a

variable {r : PhasedCategories}
set_option genInjectivity false

structure GradedEvaluation (R : FilmEvaluation K r) where
  evaluate {h : PhaseMode} {s : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s} (a : WireMovie K x y) : (r.C s).cohomHom x y
  respectsRelations {h : PhaseMode} {s : PhasedSite h} (x y : EnhancedSewing.PhasedTangle s) : BallGerm.RespectsRelations (evaluate (x := x) (y := y))
  grading {h : PhaseMode} {s : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s} (a : WireMovie K x y) :
    Morita.Homogeneous (degree a) (evaluate a)
  idle {h : PhaseMode} {s : PhasedSite h} (x : EnhancedSewing.PhasedTangle s) : evaluate (idle K (decoratedTangle x)) = (r.C s).one x
  splice {h : PhaseMode} {s : PhasedSite h} {x y z : EnhancedSewing.PhasedTangle s} (a : WireMovie K y z) (b : WireMovie K x y) :
    evaluate (splice a b) = evaluate a ⋄ evaluate b
  placeUnary {h : PhaseMode} {s t : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s}
    (e : UnaryOp s t) (a : WireMovie K x y) :
    evaluate (mapWire e a) = (r.one e).mapCohomology (evaluate a)
  pair {h : PhaseMode} {s t u : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s} {i j : EnhancedSewing.PhasedTangle t}
    (e : BinaryOp s t u) (a : WireMovie K x y) (b : WireMovie K i j) :
    evaluate (pairWire e a b) = (r.binaryOp e).mapCohomology₂ (evaluate a) (evaluate b)
  mirror {h : PhaseMode} {s : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s} (a : WireMovie K x y) :
    evaluate (reflectWire a) = (r.rev s).mapCohomology (evaluate a)
  via {h : PhaseMode} {s : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s} (a : WireMovie K x y) (p : PhasedFilm K x y) :
    RepresentsGerms a.val p.toPhasedDiagram → evaluate a = R.eval p

variable {R : FilmEvaluation K r}

abbrev GradedEvaluation.linear (P : GradedEvaluation R) (x y : EnhancedSewing.PhasedTangle s) :
    CylinderMovie.SkeinModule K (decoratedTangle x) (decoratedTangle y) →ₗ[ℂ]
      (r.C s).cohomHom x y :=
  (P.respectsRelations x y).lift

theorem GradedEvaluation.linear_classOf (P : GradedEvaluation R) (a : WireMovie K x y) :
    P.linear _ _ (classOf a) = P.evaluate a :=
  (P.respectsRelations ..).lift_classOf _

/-- Insert one movie at a pair of slots. -/
abbrev leftWire (e : BinaryOp s t u) (j : EnhancedSewing.PhasedTangle t) (a : WireMovie K x y) :
    WireMovie K (e.obj x j) (e.obj y j) :=
  pairWire e a (idle K (decoratedTangle j))

abbrev rightWire {i j : EnhancedSewing.PhasedTangle t} (e : BinaryOp s t u)
    (x : EnhancedSewing.PhasedTangle s) (b : WireMovie K i j) :
    WireMovie K (e.obj x i) (e.obj x j) :=
  pairWire e (idle K (decoratedTangle x)) b

theorem GradedEvaluation.left (P : GradedEvaluation R) (e : BinaryOp s t u)
    (j : EnhancedSewing.PhasedTangle t) (a : WireMovie K x y) :
    P.evaluate (leftWire e j a) = (r.binaryOp e).mapCohomology₂ (P.evaluate a) ((r.C t).one j) := by
  rw [leftWire, P.pair, P.idle]

theorem GradedEvaluation.right {i j : EnhancedSewing.PhasedTangle t} (P : GradedEvaluation R)
    (e : BinaryOp s t u)
    (x : EnhancedSewing.PhasedTangle s) (b : WireMovie K i j) :
    P.evaluate (rightWire e x b) = (r.binaryOp e).mapCohomology₂ ((r.C s).one x)
      (P.evaluate b) := by
  rw [rightWire, P.pair, P.idle]

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting BallGerm PhasedTangle EnhancedSewing Skein
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {K : BallOperations} {h : PhaseMode} [HasMovieOperations]

private abbrev ReorientedMovie {t : PhasedSite h} (x y : EnhancedSewing.PhasedTangle t)
    (K : BallOperations)
    (d : Orientation.Field t.piece.body.inner.domain) :=
  WireMovie K (PhasedTangle.orient d y) (PhasedTangle.orient d x)

private abbrev ReorientationMap (r : PhasedCategories) (t : PhasedSite h)
    (d : Orientation.Field t.piece.body.inner.domain) :=
  Morita.QuasiFunctor (r.C t) (r.C (t.orient d)).op (PhasedTangle.orient d)

private abbrev reflectReoriented {t : PhasedSite h} {x y : EnhancedSewing.PhasedTangle t}
    {d} (e : t.piece.cell.orientation.neg = d) (a : WireMovie K x y) : ReorientedMovie x y K d :=
  Eq.mp (congrArg (ReorientedMovie x y K) e) (reflectWire a)

variable {s : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s.minus}

def unmirror (a : WireMovie K x y) :
    WireMovie K (PhasedTangle.unminus y) (PhasedTangle.unminus x) :=
  reflectReoriented (t := s.minus) s.piece.cell.orientation.neg_neg a

private lemma reflectReoriented_eq {t : PhasedSite h} {x y : EnhancedSewing.PhasedTangle t}
    {d} (e : t.piece.cell.orientation.neg = d) (a : WireMovie K x y) :
    (reflectReoriented e a).val =
      ⟨gaugePull (Ambient (t.orient d).piece) (B := Ambient t.piece) (Prod.map id backward) 1
          a.val.field,
       a.val.labeledGerms.map (LabeledGerm.map (U := cylinder t.piece) (cylinder (t.orient d).piece) (Prod.map id backward))⟩ := by
  cases e
  rfl

lemma unmirror_eq (a : WireMovie K x y) :
    (unmirror a).val =
      ⟨gaugePull (Ambient s.piece) (B := Ambient s.minus.piece) (Prod.map id backward) 1
          a.val.field,
       a.val.labeledGerms.map (LabeledGerm.map (U := cylinder s.minus.piece) (cylinder s.piece) (Prod.map id backward))⟩ :=
  reflectReoriented_eq (t := s.minus) s.piece.cell.orientation.neg_neg a

variable {r : PhasedCategories} {R : FilmEvaluation K r}

private lemma reflectReoriented_evaluate (P : GradedEvaluation R) {t : PhasedSite h}
    {x y : EnhancedSewing.PhasedTangle t}
    {d} (e : t.piece.cell.orientation.neg = d) (a : WireMovie K x y) :
    P.evaluate (x := PhasedTangle.orient d y) (y := PhasedTangle.orient d x)
      (reflectReoriented e a) =
      (Eq.mp (congrArg (ReorientationMap r t) e) (r.rev t)).mapCohomology (P.evaluate a) := by
  cases e
  exact P.mirror a

lemma GradedEvaluation.unmirror_evaluate (P : GradedEvaluation R) (a : WireMovie K x y) :
    P.evaluate (unmirror a) = (r.unrev s).mapCohomology (P.evaluate a) :=
  reflectReoriented_evaluate P (t := s.minus) s.piece.cell.orientation.neg_neg a

end

end OAI.Geometry.Skein.CylinderMovie
