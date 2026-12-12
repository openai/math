import OAI.Geometry.Skein.Collar.CupsAndCaps
import OAI.Geometry.Skein.MarkingReversal

/-!
Reflection of cylinder labels gives the compatibility condition for evaluating adjoint pairs.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Collar SeamAction Cylinder FramedFamily
open Function

variable {h : PhaseMode}

private lemma PhasedTangle.unary_ext_of_surjective {M N : Manifold.Collars.CollaredPiece 2}
    {b : Background h M} {c : Background h N} {F G : Unary b c}
    (e : (F.placements ()).f = (G.placements ()).f) (g : F.gauges = G.gauges)
    (s : Surjective (F.placements ()).f) :
    F = G := by
  refine Insertion.ext (fun _ => e) g ?_ ?_
  · funext x
    apply tangle_ext
    funext y
    obtain ⟨v, rfl⟩ := s y
    rw [← (place_here (F.placements ()) v).cancel, F.pull_insertRaw, e, G.pull_insertRaw]
  · funext x
    apply DecoratedTangle.ext
    funext y
    obtain ⟨v, rfl⟩ := s y
    rw [← gaugePull_cancel (g := F.gauges ()) (place_here (F.placements ()) v).bij.2, F.pull_insert,
        e, g, G.pull_insert]

lemma EnhancedSewing.UnaryOp.pinned {s t : PhasedSite h} {f g : UnaryOp s t}
    (e : f.embedding.f = g.embedding.f) (p : Surjective f.embedding.f) :
    f = g := by
  suffices ∀ (F G : Unary (site s) (site t)) (h k),
      F = G → asPhasedUnary s t F h = asPhasedUnary s t G k from
    this (phasedUnary f) (phasedUnary g) rfl rfl (unary_ext_of_surjective e rfl p)
  rintro _ _ _ _ rfl
  rfl

variable {a : BoundaryColor h} {Y : Manifold.Collars.OrientedManifold 2}

private lemma PhasedTangle.nullary_eq_of_heq {b d : Fin 0 → BoundaryColor h}
    {x : Expression b a} {y : Expression d a}
    (e : HEq x y) :
    x.configuration = y.configuration := by
  cases show b = d from funext (fun i => Fin.elim0 i)
  cases e; rfl

lemma Collar.ClosedExpression.wire_switched_minus (x : ClosedExpression a) :
    (x.switched .minus).wire = x.wire.minus :=
  congrArg (basedTangle a.minus.site) <| (nullary_eq_of_heq (x.heq_switched .minus)).trans (Expression.configuration_minus (ι := Fin 0) x)

lemma SeamAction.cylinderFlip_uno (p q : SurfacePoints h Y) :
    (cylinderFlip p q).unaryExpression.uno = labelOperations.backtrack p q := by
  symm
  apply UnaryOp.pinned
  · rw [labelOperations.bounce_map, UnaryEmbedding.unaryExpression_uno_e]; rfl
  · rw [labelOperations.bounce_map]
    intro x
    exact ⟨(x.1, reverseBand x.2), Prod.ext rfl (bounce_bounce _)⟩

lemma SeamAction.cylinderReverse_wire (p q : SurfacePoints h Y) (x) :
    (cylinderReverse p q x).wire = labelOperations.bar x.wire := by
  have k := ClosedExpression.wire_switched_minus (cylinderReverse p q x)
  rw [cylinderReverse_switched, UnaryEmbedding.sendClosedExpression_wire, cylinderFlip_uno] at k
  exact congrArg PhasedTangle.unminus k.symm

namespace Collar.MarkedObject

variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {p q : SurfacePoints h Y}

lemma bar_intervalColorPhaseChange
    (x : MarkedObject E (intervalColor p q)) (y : MarkedObject E (intervalColor q p))
    (h : y.closedExpression = cylinderReverse p q x.closedExpression) :
    y.wire = labelOperations.bar x.wire := by
  rw [← y.wire_eq, h, cylinderReverse_wire, x.wire_eq]

end Collar.MarkedObject

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.PairingDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing Collar SeamAction CylinderReparam Skein BallGerm
  CylinderMovie
open OAI.CategoryTheory.DG.PathColor hiding Diagram

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (t : Reflection E)

private def castHom {A : DGCat} {a b u v : A.Obj} (x : GrassmannHomH A a b)
    (l : u = a) (r : v = b) :
    GrassmannHomH A u v :=
  l.symm ▸ r.symm ▸ x

private lemma heq_castHom {A : DGCat} {a b u v : A.Obj} (x : GrassmannHomH A a b)
    (l : u = a) (r : v = b) :
    HEq (castHom x l r) x := by cases l; cases r; rfl

variable (s : OAI.CategoryTheory.DG.PathColor.SingleEdge (SurfacePoints h Y))
variable (x : MarkedObject E (intervalColor s.tgt s.src))
  (y : MarkedObject E (intervalColor s.src s.tgt))

lemma seed_pin (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :
    (inducedPair E s).basepoint = (markedAction E Y).generator (.unit s.tgt) :=
  (inducedPair_basepoint s E).trans (MarkedObject.identityObject_pin E _).symm

lemma inducedPair_eq_composite :
    (inducedPair E s).arrow.obj (x.both y) = (markedAction E Y).composite x.mark y.mark :=
  (stack_join s x y .half).trans (x.composite_eq_join_label y .half).symm

def adjointPair (d : (markedAction E Y).Adj x.mark y.mark) :
    (inducedPair E s).PointedHom (x.both y) :=
  castHom (GrassmannH.pure d.η) (seed_pin s E) (inducedPair_eq_composite s x y)

lemma heq_adjointPair (d : (markedAction E Y).Adj x.mark y.mark) :
    HEq (adjointPair s x y d) (GrassmannH.pure d.η) :=
  heq_castHom ..

def dualPair (e : y.closedExpression = cylinderReverse _ _ x.closedExpression) :
    ((comparisonDiagram t).pairedAction Y).Pairing s (x.both y) :=
  castHom (GrassmannH.one (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory
        (E.obj ctx⟦intervalColor s.src s.tgt⟧)) y.label)
    (congrArg Prod.snd (comparisonDiagram_both t s x y e))
    (congrArg Prod.fst (comparisonDiagram_both t s x y e))

lemma heq_dualPair (e : y.closedExpression = cylinderReverse _ _ x.closedExpression) :
    HEq (dualPair t s x y e)
      (GrassmannH.one (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory
            (E.obj ctx⟦intervalColor s.src s.tgt⟧)) y.label) :=
  heq_castHom ..

variable {K : PathRepFunctor} {B : BallOperations} [HasMovieOperations] [IntervalOperations]

def EvaluatesAllPairs (p : (comparisonDiagram t).DescendedAction K) (T : MovieEvaluation B E) :
    Prop :=
  ∀ {Y : Manifold.Collars.OrientedManifold 2} (s : OAI.CategoryTheory.DG.PathColor.SingleEdge (SurfacePoints h Y))
    (x : MarkedObject E (intervalColor s.tgt s.src)) (y : MarkedObject E
        (intervalColor s.src s.tgt))
    (e : y.closedExpression = cylinderReverse _ _ x.closedExpression)
    (u : T.DualityData x y),
      EvaluatesPair p Y s (x.both y) (adjointPair s x y u.adj) (dualPair t s x y e)

end

end OAI.Geometry.Skein.PairingDescent
