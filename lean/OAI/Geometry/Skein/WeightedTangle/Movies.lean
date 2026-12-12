import OAI.Geometry.Skein.CylinderMovie.PlacementNaturality
import OAI.Geometry.Skein.CylinderMovie.TraceSquares
import OAI.Geometry.Skein.WeightedTangle.TwistSystem

/-!
Moving contexts give paths of closed terms. A movie evaluation assigns arrows to these paths and
respects splicing and insertion.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open CylinderMovie Skein TangleCategory
variable {M N : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism}
  {s : WeightedTangle.Boundary M} {t : WeightedTangle.Boundary N}
  {x y : DecoratedTangle s} {F G : Unary s t} {g : Prop}

local notation "I" => Topology.Prism.interval

lemma intervalChange : SmoothChangeOn (vec ℝ) R unitIntervalSet unitIntervalSet id :=
  ⟨fun _ h => h, fun _ _ => (smoothAt_of_global contDiff_id.contMDiff _).smoothGermWithin⟩

lemma objectPath_plot (j : ObjectPath x y) :
    DecoratedTanglePlot (fun p : I => j.curve p.val) :=
  (j.smoothFamily.reparam intervalChange).family.plot

lemma operationPath_plot (r : OperationPath F G) :
    InsertionPlot (fun p : I => r.curve p.val) :=
  (r.smoothFamily.reparam intervalChange).family.plot

abbrev ClosedPath.ofIsotopy (X : Labels) (j : ObjectPath x y) :
    ClosedPath X g (fun _ : I => Site.weightZero s ⟨x⟩) 0 1 :=
  ClosedPath.weightZero X (objectPath_plot j) 0 1

abbrev NondegenerateInput (M N : Manifold.Collars.CollaredPiece 2) :=
  NondegenerateInputs (fun _ : Unit => M) N

abbrev weightZeroContext (X : Labels) (F : Unary s t) (big : NondegenerateInput M N)
    (hs : Nonempty (DecoratedTangle s)) (ht : Nonempty (DecoratedTangle t)) :
    Context X g (Site.weightZero s hs) (Site.weightZero t ht) :=
  Term.weightZero X (fun _ => hs) ht F big

lemma fill_weightZeroContext (X : Labels) (F : Unary s t) (big : NondegenerateInput M N)
    (hs : Nonempty (DecoratedTangle s)) (ht : Nonempty (DecoratedTangle t))
      (x : DecoratedTangle s) :
    (weightZeroContext X (g := g) F big hs ht).fill (ClosedTerm.weightZero X x) =
      ClosedTerm.weightZero X (applyUnary F x) :=
  Term.plug_weightZero F big (fun _ => x)

namespace MovingContext

variable (X : Labels) (r : OperationPath F G) (big : NondegenerateInput M N)
  (hs : Nonempty (DecoratedTangle s)) (ht : Nonempty (DecoratedTangle t))

def placementPath : MovingContext X g (fun _ : I => Site.weightZero s hs)
    (fun _ => Site.weightZero t ht) 0 1 :=
  TermPath.reg 0 1 (TermPlot.pure X
    (RegularOpPlot.weightZero (fun _ _ => hs) (fun _ => ht) big (operationPath_plot r)
      (x := fun _ _ => hs.some) (fun _ => .const _)))

lemma placementPath_atP (p : I) :
    (placementPath X (g := g) r big hs ht).atP p =
      weightZeroContext X (r.curve p.val) big hs ht := rfl

lemma placementPath_lo :
    (placementPath X (g := g) r big hs ht).lo = weightZeroContext X F big hs ht :=
  congrArg (weightZeroContext X · big hs ht) r.start

lemma placementPath_constant (x : DecoratedTangle s) :
    (placementPath X (g := g) r big hs ht).fill (TermPath.const 0 1 (ClosedTerm.weightZero X x)) =
      ClosedPath.ofIsotopy X (r.onAct x) :=
  TermPath.ext (funext fun p => fill_weightZeroContext X (r.curve p.val) big hs ht x)

end MovingContext

structure MovieEvaluation [HasMovieOperations] (K : BallOperations) (A : OrdinaryTheory) where
  evaluate {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (a : Movie K x y) :
    Arrow A.interpretation (Site.weightZero s ⟨x⟩)
  route {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (a : Movie K x y) :
    (evaluate a).Route (ClosedTerm.weightZero A.labels x) (ClosedTerm.weightZero A.labels y)
  grade {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (a : Movie K x y) :
    (evaluate a).grade (CylinderMovie.degree a)
  replays {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} {a b : Movie K x y} :
    Isotopic a b → evaluate a = evaluate b
  splice {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y z : DecoratedTangle s} (a : Movie K y z) (b : Movie K x y) :
    evaluate (splice a b) = evaluate a * evaluate b
  trace {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (j : ObjectPath x y) :
    evaluate (j.trace K) = A.transport.transportId (ClosedPath.ofIsotopy A.labels j)
  eval_unary {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {t : WeightedTangle.Boundary N} {x y : DecoratedTangle s}
      (F : Unary s t) (big : NondegenerateInput M N) (a : Movie K x y) :
    evaluate (placeUnary F a) = A.action.applyContext (weightZeroContext A.labels F big ⟨x⟩ ⟨applyUnary F x⟩) (evaluate a)

namespace MovieEvaluation

variable [HasMovieOperations] {K : BallOperations} {A : OrdinaryTheory} (B : MovieEvaluation K A)

lemma eval_isotopy (j : ObjectPath x y) (h : ConstantNearEnds j.curve) :
    B.evaluate (j.traceMovie K h) = A.transport.transportId (ClosedPath.ofIsotopy A.labels j) :=
  (B.replays (run_trace K j h)).trans (B.trace j)

lemma eval_movingInsertion (r : OperationPath F G) (h : ConstantNearEnds r.curve)
    (big : NondegenerateInput M N)
    (a : Movie K x y) :
    B.evaluate (placeAlong r h a) =
      A.transport.carry (MovingContext.placementPath A.labels r big ⟨x⟩ ⟨applyUnary F x⟩)
        (B.evaluate a) := by
  rw [B.replays (placeAlong_finalSlice r h a), B.splice, B.trace, B.eval_unary F big,
      A.transport.carry_eq,
    MovingContext.placementPath_lo, (B.route a).2, MovingContext.placementPath_constant]

end MovieEvaluation

end

end OAI.Geometry.Skein.WeightedTangle
