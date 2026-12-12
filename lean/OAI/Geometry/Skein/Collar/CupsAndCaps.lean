import OAI.Geometry.Skein.Collar.MarkedStacking
import OAI.Geometry.Skein.Collar.MotionInvariance
import OAI.Geometry.Skein.CupCap.Duality
import OAI.Geometry.Skein.Cylinder.HeightInterpolation

/-!
Cup and cap movies give duality data for marked cylinders. Stacking and sliding a collar respect
their evaluation.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open _root_.CategoryTheory OAI.CategoryTheory.DG CouponArray EnhancedSewing PhasedTangle
open SeamAction Cylinder CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {p q r : SurfacePoints h Y}
open Skein BallGerm CylinderMovie CupCap OAI.CategoryTheory.DG.BarGluing
namespace MovieEvaluation

variable {K : BallOperations} [HasMovieOperations]

variable [IntervalOperations]

structure DualityData (T : MovieEvaluation K E) (x : MarkedObject E (intervalColor p q))
    (y : MarkedObject E (intervalColor q p)) where
  bar : y.wire = labelOperations.bar x.wire
  adj : (markedAction E Y).Adj x.mark y.mark
  evaluate : adj.degree = degreeShift (label p q)
  cup (g : OrderedPair) {s : SmoothCutoff} (h : Covers s x.configuration.flat) :
    T.EvaluatesTo (MarkedObject.identityObject E p) (x.join y g)
      (cupSmoothCutoff K x.configuration g h).val (.put adj.η)
  cap (g : OrderedPair) {s : SmoothCutoff} (h : Covers s x.configuration.flat) :
    T.EvaluatesTo (y.join x g) (MarkedObject.identityObject E q)
      (capSmoothCutoff K x.configuration g h).val (.put adj.ε)

def HasDuals (T : MovieEvaluation K E) : Prop :=
  ∀ {Y : Manifold.Collars.OrientedManifold 2} {p q : SurfacePoints h Y}
    (x : MarkedObject E (intervalColor p q)) (y : MarkedObject E (intervalColor q p)),
    y.wire = labelOperations.bar x.wire → Nonempty (DualityData T x y)

variable {T : MovieEvaluation K E}

theorem DualityData.cupExpression {x : MarkedObject E (intervalColor p q)}
    {y : MarkedObject E (intervalColor q p)}
    (C : T.DualityData x y) (g : OrderedPair) :
    T.EvaluatesTo (MarkedObject.identityObject E p) (x.join y g)
      (cupMovie K x.configuration g).val (.put C.adj.η) :=
  C.cup _ _

theorem HasDuals.adj (ht : T.HasDuals) (m : ClosedExpression (intervalColor p q))
    (n : ClosedExpression (intervalColor q p))
    (h : n.wire = labelOperations.bar m.wire) :
    ∃ d : (markedAction E Y).Adj (.mark m) (.mark n), d.degree = degreeShift (label p q) := by
  obtain ⟨d⟩ := ht (m.markedObject E) (n.markedObject E) h
  exact ⟨d.adj, d.evaluate⟩

theorem HasDuals.adj_zero (ht : T.HasDuals) (m n : ClosedExpression (intervalColor p p))
    (h : n.wire = labelOperations.bar m.wire) :
    ∃ d : (markedAction E Y).Adj (.mark m) (.mark n), d.degree = 0 := by
  obtain ⟨d, e⟩ := ht.adj m n h
  exact ⟨d, e.trans (sub_self _)⟩

theorem HasDuals.hasRight (ht : T.HasDuals) (x : MarkedObject E (intervalColor p q)) :
    (markedAction E Y).HasRight x.mark := by
  let y := MarkedObject.ofWire E (intervalColor q p) (labelOperations.bar x.wire)
  obtain ⟨d⟩ := ht x y rfl
  exact ⟨_, ⟨d.adj⟩⟩

theorem HasDuals.hasLeft (ht : T.HasDuals) (x : MarkedObject E (intervalColor p q)) :
    (markedAction E Y).HasLeft x.mark := by
  let y := MarkedObject.ofWire E (intervalColor q p) (labelOperations.bar x.wire)
  obtain ⟨d⟩ := ht y x (MarkedObject.reflectionFunctor_involutive x.wire).symm
  exact ⟨_, ⟨d.adj⟩⟩

theorem HasDuals.rigid (ht : T.HasDuals)
    (hg : ∀ p q : SurfacePoints h Y,
      (E.obj ctx⟦intervalColor p q⟧).bundled.Generates (fun x : MarkedObject E (intervalColor p q) => x.label)) :
    (markedAction E Y).Rigid := by
  constructor
  · intro p q M hM
    refine hg p q M fun x => ?_
    dsimp only
    rw [← x.pin]
    exact hM ⟨_, ht.hasRight x⟩
  · intro p q M hM
    refine hg p q M fun x => ?_
    dsimp only
    rw [← x.pin]
    exact hM ⟨_, ht.hasLeft x⟩

end MovieEvaluation

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set
open _root_.CategoryTheory OAI.CategoryTheory.DG CouponArray
open Skein EnhancedSewing PhasedTangle BallGerm CylinderMovie Collar

variable {h : PhaseMode} {K : BallOperations}

namespace CylinderMovie
open FramedFamily

variable {M N : Manifold.Collars.CollaredPiece 2} {a a' : Background h M} {b b' : Background h N}
variable {F : Unary a b} {G : Unary a' b'}
variable {P : Picture K M} {Q R : Picture K N}

/-- Uniqueness at fixed placement agreeing on the image of one input. Signatures and inputs
themselves may differ. -/
theorem UnaryPlaced.unique_at (hQ : UnaryPlaced F P Q) (hR : UnaryPlaced G P R)
    (e : (F.placements ()).f = (G.placements ()).f) (g : F.gauges () = G.gauges ())
    (x : DecoratedTangle a) (y : DecoratedTangle a') (p : (applyUnary F x).field =
        (applyUnary G y).field) :
    Q = R := by
  refine GermDiagram.ext ?_ (by rw [hQ.pins, hR.pins, e])
  funext z
  by_cases hz : z.1 ∈ range (G.placements ()).f
  · obtain ⟨w, t⟩ := z
    obtain ⟨u, rfl⟩ := hz
    have h := hQ.field
    rw [e, g, ←hR.field] at h
    exact (gaugePull_cancel (((place_here _ _).prod localDiffeoAt_id).bij.2)).mp (congrFun h (u, t))
  · refine (hQ.out x (by rw [e]; exact hz)).trans ?_
    rw [hR.out y hz]
    exact gaugePull_mono (congrFun p _)

end CylinderMovie

namespace Collar

variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable {Y : Manifold.Collars.OrientedManifold 2} {p q r : SurfacePoints h Y}

open Cylinder CylinderReparam Manifold.Cutting.ProperCut

namespace MovieEvaluation

variable [HasMovieOperations] {T : MovieEvaluation K E}

section
variable {c d : BoundaryColor h} {i j : MarkedObject E c}
variable {P : Picture K c.site.piece} {Q : Picture K d.site.piece}
variable {u : OAI.CategoryTheory.DG.BarGluing.BundledDGHom (E.obj ctx⟦c⟧)}
variable {a : Background h c.site.piece} {b : Background h d.site.piece}

theorem EvaluatesTo.by_plant (hP : T.EvaluatesTo i j P u)
    (t : UnaryExpression c d)
    {F : Unary a b} (hQ : UnaryPlaced F P Q)
    (e : (F.placements ()).f = t.uno.embedding.f) (g : F.gauges () = 1)
    (x : DecoratedTangle a)
    (hp : (applyUnary F x).field = (decoratedTangle (i.one t).wire).field) :
    T.EvaluatesTo (i.one t) (j.one t) Q (u.map (E.map t.erased)) := by
  obtain ⟨M, rfl, rfl⟩ := hP
  rw [hQ.unique_at (placeUnary_spec (phasedUnary t.uno) M) e g x (decoratedTangle i.wire) hp]
  exact ⟨_, rfl, T.baton_plant ..⟩

end

omit [HasMovieOperations] in
private theorem e_left (p q r : SurfacePoints h Y) (g : OrderedPair)
    (x : ClosedExpression (intervalColor p q)) :
    ((stackUnaryExpression p q r (forkStrips g)).left x).uno.embedding.f =
      Prod.map id g.r.bandMap := by
  rw [BinaryExpression.left_e, stackUnaryExpression_two]
  rfl

omit [HasMovieOperations] in
private theorem e_right (p q r : SurfacePoints h Y) (g : OrderedPair)
    (y : ClosedExpression (intervalColor q r)) :
    ((stackUnaryExpression p q r (forkStrips g)).right y).uno.embedding.f =
      Prod.map id g.l.bandMap := by
  rw [BinaryExpression.right_e, stackUnaryExpression_two]
  rfl

variable [IntervalOperations]

theorem EvaluatesTo.stack_left
    {y y' : MarkedObject E (intervalColor q r)} {u : OAI.CategoryTheory.DG.BarGluing.BundledDGHom (E.obj ctx⟦intervalColor q r⟧)}
    {a a' : DecoratedTangle (label q r).signature}
    {M : Movie K a a'} (h : T.EvaluatesTo y y' M.val u)
    (x : MarkedObject E (intervalColor p q)) (g : OrderedPair)
    {i : DecoratedTangle (label p q).signature} (e : x.configuration = i) :
    T.EvaluatesTo (x.join y g) (x.join y' g) (concatPathClass (CylinderMovie.idle K i) M rfl g).val
      (u.map ((markedAction E Y).left x.mark r)) := by
  subst i
  rw [x.left r g, ← x.join_from_left y, ← x.join_from_left y']
  have d : (label p q).tgt = (label q r).src := rfl
  refine h.by_plant _ (placeBinary_spec (joinOp d g) (CylinderMovie.idle K x.configuration) M).unaryPlacedR
    ((joinSpec d g).placeR.trans (e_left p q r g x.closedExpression).symm)
    (congrFun (joinSpec d g).gauge true)
    y.configuration ?_
  rw [x.join_from_left y]
  exact congrArg DecoratedTangle.field (x.join_configuration y g).symm

theorem EvaluatesTo.stack_right
    {x x' : MarkedObject E (intervalColor p q)} {u : OAI.CategoryTheory.DG.BarGluing.BundledDGHom (E.obj ctx⟦intervalColor p q⟧)}
    {a a' : DecoratedTangle (label p q).signature}
    {M : Movie K a a'} (h : T.EvaluatesTo x x' M.val u)
    (y : MarkedObject E (intervalColor q r)) (g : OrderedPair)
    {i : DecoratedTangle (label q r).signature} (e : y.configuration = i) :
    T.EvaluatesTo (x.join y g) (x'.join y g) (concatPathClass M (CylinderMovie.idle K i) rfl g).val
      (u.map ((markedAction E Y).right y.mark p)) := by
  subst i
  rw [y.right p g, ← x.join_from_right y, ← x'.join_from_right y]
  have d : (label p q).tgt = (label q r).src := rfl
  refine h.by_plant _ (placeBinary_spec (joinOp d g) M (CylinderMovie.idle K y.configuration)).unaryPlacedL
    ((joinSpec d g).placeL.trans (e_right p q r g y.closedExpression).symm)
    (congrFun (joinSpec d g).gauge false)
    x.configuration ?_
  rw [x.join_from_right y]
  exact congrArg DecoratedTangle.field (x.join_configuration y g).symm

end MovieEvaluation
end Collar

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open _root_.CategoryTheory OAI.CategoryTheory.DG CouponArray EnhancedSewing PhasedTangle
open SeamAction Cylinder CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {p q r : SurfacePoints h Y}
open Skein BallGerm CylinderMovie CupCap OAI.CategoryTheory.DG.BarGluing
namespace MovieEvaluation

variable {K : BallOperations} [HasMovieOperations]

variable {a : BoundaryColor h} {b : Background h a.site.piece}
variable {i j : DecoratedTangle b}

/-- Change-signature form of `evaluatesTo_motion`. -/
theorem evaluatesTo_trace (T : MovieEvaluation K E) (x y : MarkedObject E a)
    (e : b = site a.site) (c : ObjectPath i j)
    (hc : IsRealizedPath x.closedExpression y.closedExpression (fun t => (c.curve t).retag e)) :
    T.EvaluatesTo x y (c.trace K).val (.one _ x.label) := by
  subst b
  exact T.evaluatesTo_motion x y c hc

end MovieEvaluation

private theorem embedding_bandEmbedding
    {s : Topology.Prism.interval → Embedding (bandRegion Y) (bandRegion Y)}
    (a b : Interval) (h : ∀ t, (s t).ambient.f = Prod.map id (a.slide b t.val).bandMap) :
    PiecewiseEmbedding s := by
  let H := interpolate (𝟙 Topology.Prism.interval) (.stationary _ a) (.stationary _ b)
  have e : s = fun t => (Rect.mk (.refl Y) (H.get t)).stroke :=
    funext fun t => Embedding.ext (h t)
  rw [e]
  exact Rect.piecewiseSmooth_stroke _ H

theorem stackPlacement_smoothlyRealizable (p q r : SurfacePoints h Y) (i j : OrderedPair) :
    Expression.SmoothlyRealizable (P := Topology.Prism.interval)
      (fun t => (stackPlacement p q r (forkStrips (i.slide j t.val))).expression) := by
  refine Expression.SmoothlyRealizable.placement _ (fun _ _ => stackPlacement_equivalent ..) ?_
  intro k hk
  fin_cases k
  · exact embedding_bandEmbedding i.l j.l fun _ => stackPlacement_l ..
  · exact embedding_bandEmbedding i.r j.r fun _ => stackPlacement_r ..

theorem MarkedObject.join_smoothlyRealizable
    (x : MarkedObject E (intervalColor p q)) (y : MarkedObject E (intervalColor q r))
      (i j : OrderedPair) :
    Expression.SmoothlyRealizable (P := Topology.Prism.interval)
      (fun t => (x.join y (i.slide j t.val)).closedExpression) := by
  exact (stackPlacement_smoothlyRealizable p q r i j).sub (c := ctx⟦⟧.color)
    (fun _ => BinaryExpression.includePair x.closedExpression y.closedExpression)
    (fun _ => fun {_ _ i} => Fin.elim0 i) (fun _ => .const _)

variable [IntervalOperations]
variable (x : MarkedObject E (intervalColor p q))

theorem MarkedObject.isRealizedPath_stack (y : MarkedObject E (intervalColor q r))
    (i j : OrderedPair) :
    IsRealizedPath (x.join y i).closedExpression (x.join y j).closedExpression (fun t =>
      ofLabel ((concatPath x.configuration y.configuration rfl i j).curve t)) := by
  refine ⟨_, x.join_smoothlyRealizable y i j,
    congrArg (fun g => (x.join y g).closedExpression) (i.slide_zero j),
    congrArg (fun g => (x.join y g).closedExpression) (i.slide_one j), fun t => ?_⟩
  rw [MarkedObject.wire_eq]
  exact congrArg ofLabel (x.join_configuration y _)

theorem MarkedObject.isRealizedPath_join_identity (i j : OrderedPair) :
    IsRealizedPath (x.join (MarkedObject.identityObject E q) i).closedExpression
      (x.join (MarkedObject.identityObject E q) j).closedExpression
      (fun t => ofLabel ((rescalePath x.configuration i.l j.l).curve t)) :=
  (x.isRealizedPath_stack _ i j).congr (fun _ _ => congrArg ofLabel
      (concat_constantDecoration x.configuration _))

namespace MovieEvaluation
variable {K : BallOperations} [HasMovieOperations]
variable {x}

theorem evaluatesTo_stack (T : MovieEvaluation K E)
    (x : MarkedObject E (intervalColor p q)) (y : MarkedObject E (intervalColor q r))
      (i j : OrderedPair)
    {u : DecoratedTangle (label p q).signature} {v : DecoratedTangle (label q r).signature}
    (hu : x.configuration = u) (hv : y.configuration = v) :
    T.EvaluatesTo (x.join y i) (x.join y j)
      ((concatPath u v rfl i j).trace K).val (.one _ (x.join y i).label) := by
  subst u v
  exact T.evaluatesTo_trace _ _ (label_signature p r) _ (x.isRealizedPath_stack y i j)

end MovieEvaluation

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open _root_.CategoryTheory OAI.CategoryTheory.DG CouponArray EnhancedSewing PhasedTangle
open SeamAction Cylinder CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {p q r : SurfacePoints h Y}
open Skein BallGerm CylinderMovie CupCap OAI.CategoryTheory.DG.BarGluing
namespace MovieEvaluation

variable {K : BallOperations} [HasMovieOperations]

section
variable {a : BoundaryColor h} {b : Background h a.site.piece}
variable {i j k : DecoratedTangle b}

theorem exists_evaluatesTo (T : MovieEvaluation K E) (x y : MarkedObject E a)
    (e : b = site a.site)
    (F : Movie K i j)
    (l : (decoratedTangle x.wire).retag e.symm = i) (r : (decoratedTangle y.wire).retag e.symm =
        j) :
    ∃ u, T.EvaluatesTo x y F.val u := by
  subst b i j
  exact ⟨_, T.evaluatesTo x y F⟩

variable {T : MovieEvaluation K E} {x y z : MarkedObject E a} {u v : BundledDGHom (E.obj ctx⟦a⟧)}
variable {F : Movie K i j} {G : Movie K j k}

theorem EvaluatesTo.grade (e : b = site a.site)
    (h : T.EvaluatesTo x y F.val u) : u.Homogeneous (CylinderMovie.degree F) := by
  subst b
  exact h.degree

theorem EvaluatesTo.via_pair (e : b = site a.site) {M : Movie K i k}
    (p : classOf (CylinderMovie.splice G F) = classOf M)
    (l : T.EvaluatesTo x y F.val u) (r : T.EvaluatesTo y z G.val v) :
    T.EvaluatesTo x z M.val (u.compTotal v) := by
  subst b
  exact (r.splice l).via p

end

variable [IntervalOperations] {A : CylinderAlgebra h}

section
variable {e : Cylinder.Boundary h Y} (a : DecoratedTangle e.signature)

private theorem span_cup (S : SkeinPresentation K A) (R : HomotopyInvariance) (i j : OrderedPair)
    {s : SmoothCutoff} (ha : Covers s a.flat) :
    classOf (CylinderMovie.splice ((concatPath a a.mirror rfl i j).trace K) (cupMovie K a i)) =
      classOf (cupSmoothCutoff K a j ha) := by
  refine Eq.trans ?_ (classOf_respectsRelations.motion (cupSmoothCutoff_motion ha)).symm
  apply S.homologyEquiv.injective
  rw [S.class_eq, S.class_eq, S.splice, S.trace]
  exact (MovieRepresentation.ofStandard S).phase_cupMap R a i j

private theorem span_cap (S : SkeinPresentation K A) (R : HomotopyInvariance) (i j : OrderedPair)
    {s : SmoothCutoff} (ha : Covers s a.flat) :
    classOf (CylinderMovie.splice (capMovie K a j) ((concatPath a.mirror a rfl i j).trace K)) =
      classOf (capSmoothCutoff K a i ha) := by
  refine Eq.trans ?_ (classOf_respectsRelations.motion (capSmoothCutoff_motion ha)).symm
  apply S.homologyEquiv.injective
  rw [S.class_eq, S.class_eq, S.splice, S.trace]
  exact ((MovieRepresentation.ofStandard S).phase_capMap R a i j).symm

end

variable {x : MarkedObject E (intervalColor p q)} {y : MarkedObject E (intervalColor q p)}

section
omit [HasMovieOperations] [IntervalOperations]
variable {B : DGCat}

private theorem comp_id_of_eq (u : BundledDGHom B) {z} (e : u.dst = z) :
    u.compTotal (.one _ z) = u := by
  subst z; exact u.compTotal_one

private theorem id_comp_of_eq (u : BundledDGHom B) {z} (e : z = u.src) :
    (BundledDGHom.one _ z).compTotal u = u := by
  subst z; exact u.one_compTotal

end

private theorem all_cup (S : SkeinPresentation K A) (R : HomotopyInvariance)
    (T : MovieEvaluation K E) (mirror : y.configuration = x.configuration.mirror) :
    ∃ u, ∀ (g : OrderedPair) {s : SmoothCutoff} (h : Covers s x.configuration.flat),
      T.EvaluatesTo (MarkedObject.identityObject E p) (x.join y g)
        (cupSmoothCutoff K x.configuration g h).val u := by
  obtain ⟨u, base⟩ := T.exists_evaluatesTo (MarkedObject.identityObject E p) (x.join y .half)
    (label_signature p p) (cupMovie K x.configuration .half) rfl
    ((x.join_configuration y .half).trans (congrArg (fun a => CylinderReparam.concat x.configuration a rfl .half) mirror))
  refine ⟨u, fun g _ h => ?_⟩
  have l :=
    EvaluatesTo.via_pair (a := intervalColor p p) (label_signature p p)
      (span_cup x.configuration S R .half g h)
    base (T.evaluatesTo_stack x y .half g rfl mirror)
  rw [comp_id_of_eq u base.dst] at l
  exact l

private theorem all_cap (S : SkeinPresentation K A) (R : HomotopyInvariance)
    (T : MovieEvaluation K E) (mirror : y.configuration = x.configuration.mirror) :
    ∃ v, ∀ (g : OrderedPair) {s : SmoothCutoff} (h : Covers s x.configuration.flat),
      T.EvaluatesTo (y.join x g) (MarkedObject.identityObject E q)
        (capSmoothCutoff K x.configuration g h).val v := by
  obtain ⟨v, base⟩ := T.exists_evaluatesTo (y.join x .half) (MarkedObject.identityObject E q)
    (label_signature q q) (capMovie K x.configuration .half)
    ((y.join_configuration x .half).trans (congrArg (fun a => CylinderReparam.concat a x.configuration rfl .half) mirror)) rfl
  refine ⟨v, fun g _ h => ?_⟩
  have m := T.evaluatesTo_stack y x g .half mirror rfl
  have e : (y.join x g).label = v.src := m.dst.trans base.src.symm
  have l :=
    EvaluatesTo.via_pair (a := intervalColor q q) (label_signature q q)
      (span_cap x.configuration S R g .half h) m base
  rw [id_comp_of_eq v e] at l
  exact l

section
open LittleDisks

private def cropFork (j : OrderedPair) : OrderedPair where
  l := OrderedPair.half.l * j.l
  r := OrderedPair.half.l * j.r
  le := by
    rw [LittleDisk.hi_mul, LittleDisk.lo_mul]
    exact OrderedPair.half.l.mono.monotone j.le

omit [HasMovieOperations] [IntervalOperations] in
private theorem grid :
    ∃ (i j k l w : OrderedPair), CupCap.Align i j k l ∧ w.l = j.r := by
  refine ⟨.half, cropFork .late, cropFork .early, .half,
    ⟨_, OrderedPair.half.r, (OrderedPair.half.l.nest_hi OrderedPair.late.r).trans OrderedPair.half.le⟩, ?_, rfl⟩
  constructor
  · dsimp only [cropFork]; rw [mul_assoc, OrderedPair.alignL]
  · dsimp only [cropFork]; rw [mul_assoc, OrderedPair.alignM, mul_assoc]
  · dsimp only [cropFork]; rw [mul_assoc, OrderedPair.alignR]

end

theorem evaluatesTo_fit (T : MovieEvaluation K E) (x : MarkedObject E (intervalColor p q))
    (i j : OrderedPair)
    {a : DecoratedTangle (label p q).signature} (h : x.configuration = a) :
    T.EvaluatesTo (x.join (MarkedObject.identityObject E q) i)
      (x.join (MarkedObject.identityObject E q) j)
      ((rescalePath a i.l j.l).trace K).val
      (.one _ ((markedAction E Y).generator x.mark)) := by
  subst a
  rw [x.pin, ← MarkedObject.label_congr (x.join_identityObject_erase i)]
  exact T.evaluatesTo_trace _ _ (label_signature p q) _ (x.isRealizedPath_join_identity i j)

section
variable {T : MovieEvaluation K E}
variable {u : BundledDGHom (E.obj ctx⟦intervalColor p p⟧)}
  {v : BundledDGHom (E.obj ctx⟦intervalColor q q⟧)}
variable (hu : ∀ g : OrderedPair,
    T.EvaluatesTo (MarkedObject.identityObject E p) (x.join y g) (cupMovie K x.configuration g).val u)
variable (hv : ∀ g : OrderedPair,
    T.EvaluatesTo (y.join x g) (MarkedObject.identityObject E q) (capMovie K x.configuration g).val v)
include hu hv

private theorem into_loop :
    (u.map ((markedAction E Y).right x.mark p)).dst =
        (v.map ((markedAction E Y).left x.mark q)).src ∧
    (u.map ((markedAction E Y).right x.mark p)).compTotal
        (v.map ((markedAction E Y).left x.mark q)) =
      .one _ ((markedAction E Y).generator x.mark) := by
  obtain ⟨i, j, k, l, w, h, d⟩ := grid

  have f := (hu i).stack_right (M := cupMovie K x.configuration i) x j rfl
  rw [MarkedObject.join_assoc h, x.identityObject_equivalent d.symm] at f
  have g := (hv l).stack_left (M := capMovie K x.configuration l) x k rfl
  refine ⟨f.dst.trans g.src.symm, ?_⟩
  have snake :
      classOf (zig K x.configuration h) = classOf ((rescalePath x.configuration j.r k.l).trace K) :=
    classOf_respectsRelations.motion (snakeIsotopies.zig_rescale ..)
  have follows := EvaluatesTo.via_pair (a := intervalColor p q) (label_signature p q) snake f g
  have m := T.evaluatesTo_fit x w k rfl
  rw [d] at m
  exact follows.unique m

private theorem out_loop (mirror : y.configuration = x.configuration.mirror) :
    (u.map ((markedAction E Y).left y.mark p)).dst =
        (v.map ((markedAction E Y).right y.mark q)).src ∧
    (u.map ((markedAction E Y).left y.mark p)).compTotal
        (v.map ((markedAction E Y).right y.mark q)) =
      .one _ ((markedAction E Y).generator y.mark) := by
  obtain ⟨i, j, k, l, w, h, d⟩ := grid
  have f := (hu l).stack_left (M := cupMovie K x.configuration l) y k mirror
  have g := (hv i).stack_right (M := capMovie K x.configuration i) y j mirror
  rw [MarkedObject.join_assoc h, y.identityObject_equivalent d.symm] at g
  refine ⟨f.dst.trans g.src.symm, ?_⟩
  have snake :
      classOf (zag K x.configuration h) = classOf
        ((rescalePath x.configuration.mirror k.l j.r).trace K) :=
    classOf_respectsRelations.motion (snakeIsotopies.zag_rescale ..)
  have follows := EvaluatesTo.via_pair (a := intervalColor q p) (label_signature q p) snake f g
  have m := T.evaluatesTo_fit y k w mirror
  rw [d] at m
  exact follows.unique m

end

omit [HasMovieOperations] [IntervalOperations] in
private theorem loop_of_batons {X Y Z : DGCat}
    {u : BundledDGHom X} {v : BundledDGHom Y} {x x' : X.Obj} {y y' : Y.Obj}
    {l : u.src = x} {r : u.dst = x'} {s : v.src = y} {t : v.dst = y'}
    {f : X ⟶ Z} {g : Y ⟶ Z} {z : Z.Obj}
    (h : (u.map f).dst = (v.map g).src ∧
      (u.map f).compTotal (v.map g) = .one _ z) :
    CompMapsToId f (u.atEnds l r) g (v.atEnds s t) z := by
  cases l; cases r; cases s; cases t
  exact (BundledDGHom.compMapsToId_iff ..).mpr h

theorem hasDuals (S : SkeinPresentation K A) (R : HomotopyInvariance) (fee : DegreeLaw)
    (T : MovieEvaluation K E) : T.HasDuals := by
  intro Y p q x y bar
  have mirror : y.configuration = x.configuration.mirror :=
    MarkedObject.configuration_bar (x := x) (y := y) bar
  obtain ⟨u, cup⟩ := all_cup (x := x) (y := y) S R T mirror
  obtain ⟨v, cap⟩ := all_cap (x := x) (y := y) S R T mirror
  have hu (g : OrderedPair) :
      T.EvaluatesTo (MarkedObject.identityObject E p) (x.join y g) (cupMovie K x.configuration g).val u :=
    cup g _
  have hv (g : OrderedPair) :
      T.EvaluatesTo (y.join x g) (MarkedObject.identityObject E q) (capMovie K x.configuration g).val v :=
    cap g _
  have gu := EvaluatesTo.grade (a := intervalColor p p) (label_signature p p)
    (F := cupMovie K x.configuration .half) (hu .half)
  have gv := EvaluatesTo.grade (a := intervalColor q q) (label_signature q q)
    (F := capMovie K x.configuration .half) (hv .half)
  rw [fee.cup] at gu
  rw [fee.cap] at gv
  let d : (markedAction E Y).Adj x.mark y.mark := {
    degree := degreeShift (label p q)
    η := u.atEnds
      ((hu .half).src.trans (MarkedObject.identityObject_pin E p).symm)
      ((hu .half).dst.trans (x.composite_eq_join_label y .half).symm)
    ε := v.atEnds
      ((hv .half).src.trans (y.composite_eq_join_label x .half).symm)
      ((hv .half).dst.trans (MarkedObject.identityObject_pin E q).symm)
    grη := gu.atEnds _ _
    grε := gv.atEnds _ _
    leftTriangle := loop_of_batons (into_loop hu hv)
    rightTriangle := loop_of_batons (out_loop hu hv mirror) }
  refine ⟨⟨bar, d, rfl, ?_, ?_⟩⟩
  · intro g _ h
    dsimp only [d]
    rw [BundledDGHom.put_atEnds]
    exact cup g h
  · intro g _ h
    dsimp only [d]
    rw [BundledDGHom.put_atEnds]
    exact cap g h

end MovieEvaluation

end

end OAI.Geometry.Skein.Collar
