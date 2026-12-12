import OAI.Geometry.Skein.CouponArray.TraceDetection
import OAI.Geometry.Skein.DiskEnhancement.OrderedBoundaries
import OAI.Geometry.Skein.SpatialAlgebra.CalibrationReflection
import OAI.Geometry.Skein.SpatialAlgebra.DiskDensity
import OAI.Geometry.Skein.SpatialAlgebra.PrismExtension
import OAI.Geometry.Skein.SpatialAlgebra.TangleAction

/-!
Reflection reverses the order of a vertical stack. This identity transports the stack compatibility
of trace data.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing PhasedTangle Cylinder CylinderReparam CylinderMovie CouponArray DiskEnhancement

variable {A : CylinderAlgebra .bare} {o : PrismExtension A} {v : ArrayAction}
variable {F : GlobalDiagram .bare} (s : IsLocal F)

abbrev diskTraceCondition (t : TestBars) (X : TracedAlgebra v o) :=
  (forgetDecoration (Rectangles .plain)).traceCondition (traceCriterion t X)

abbrev rectDiagram (F : GlobalDiagram .bare) :=
  (forgetDecoration (Rectangles .plain)).restrictDiagram.obj (diskDiagram F)

abbrev diskLocal (s : IsLocal F) : IsLocal (rectDiagram F) :=
  (forgetDecoration (Rectangles .plain)).isLocal_restrictDiagram _
    (s.restrictSignatures (diskSignatures .bare))

abbrev rectHistory (E : DiskHistory o F) : History o (rectDiagram F) :=
  (forgetDecoration (Rectangles .plain)).history E

abbrev diskBarAlgebra (v : ArrayAction) (s : IsLocal F) :=
  castBarAction v (diskLocal s)

abbrev diskDecompositionChart (v : ArrayAction) (s : IsLocal F) (E : DiskHistory o F) :=
  castTracedAlgebra v (diskLocal s) (rectHistory E)

def diskComparison (v : ArrayAction) (s : IsLocal F) : FamilyComparison s (diskBarAlgebra v s) where
  compareFamily a := MarkedDG.strict (restrictFiber F a)
  iso a := inferInstanceAs (IsIso (MarkedDG.Q.map (restrictFiber F a)))
  obj _ _ := rfl
  pose e i := s.restrictFiber_partialAction (v.induce e i)

def modelComparison {X Y : BarAlgebra v} (g : X ⟶ Y) [IsIso g]
    (w : FamilyComparison s Y) : FamilyComparison s X where
  compareFamily a := g.app a ≫ w.compareFamily a
  iso _ := by infer_instance
  obj a x := by rw [MarkedDG.comp_obj,Function.comp_apply,g.obj,w.obj]
  pose e i := (g.barAction_sq e i).comp (w.pose e i)

lemma nonempty_familyComparison {X : TracedAlgebra v o} {E : DiskHistory o F}
    {t : TestBars} (r : Recognizable t X)
    (h : (diskTraceCondition t X).allow (s.restrictSignatures (diskSignatures .bare)) E) :
    Nonempty (FamilyComparison s X.image) := by
  change Nonempty (TestIso t X (diskDecompositionChart v s E)) at h
  obtain ⟨g, hg⟩ := r.extends_to _ h.some
  let := hg.iso
  exact ⟨modelComparison s g (diskComparison v s)⟩

variable {s : IsLocal F}

abbrev CalibrationMap.diskHistory (r : CalibrationMap A s) : DiskCohomologyMap A F :=
  fun x y => inv (r.fiberMap (boundaryPair x y).signature)

abbrev forgetRectangular := forgetDecoration (Rectangles .plain)

@[reassoc] lemma rectHistory_evaluateAt {P : Topology.Prism} (E : DiskHistory o F)
    (a : EdgeColor P) (p : P) :
    (rectHistory E).evaluateAt a p =
      CohomologyCat.Q.map (forgetRectangular.fiberMap (diskDiagram F) a) ≫
        E.evaluateAt (forgetRectangular.color a) p :=
  assoc (CohomologyCat.Q.map (forgetRectangular.fiberMap (diskDiagram F) a))
    (E.link (forgetRectangular.color a)) (o.eval _ p)

private abbrev diskComparisonMap {x y : FrameRow} (p : NonemptyFiber x y) :=
  forgetRectangular.fiberMap (diskDiagram F) (pointColor p) ≫ diskRestriction F
    (diskColor (boundaryPair x y).signature p) Topology.Prism.unit.point

private lemma diskComparisonMap_comp_enterActual {x y : FrameRow} (p : NonemptyFiber x y) :
    diskComparisonMap (F := F) p ≫ toVertexFiber F (boundaryPair x y).signature =
      restrictFiber F (pointColor p) := by
  erw [diskComparisonMap, assoc, diskRestriction_vertex]
  exact DecorationMap.restrictFiber F forgetRectangular (pointColor p)

private lemma comparePoint_diskComparison (v : ArrayAction) (s : IsLocal F)
    {x y : FrameRow} (p : NonemptyFiber x y) :
    (diskComparison v s).comparePoint p = MarkedDG.strict (diskComparisonMap p) := by
  apply (cancel_mono (FamilyComparison.toHead F p)).mp
  rw [FamilyComparison.comparePoint_toHead]
  exact ((MarkedDG.strict_comp _ _).symm.trans (congrArg MarkedDG.strict (diskComparisonMap_comp_enterActual p))).symm

lemma aligned_diskComparison (v : ArrayAction) {r : CalibrationMap A s} {E : DiskHistory o F}
    (e : r.RealizesHistory E) :
    (diskComparison v s).Aligned (rectHistory E).toTrace r.diskHistory := by
  intro x y p
  dsimp only [CalibrationMap.diskHistory]
  erw [IsIso.comp_inv_eq, rectHistory_evaluateAt E (pointColor p), assoc,
    e (forgetRectangular.color (pointColor p)), comparePoint_diskComparison, CohomologyCat.strict_cohomology,
    diskComparisonMap, Functor.map_comp]
  rfl

variable [IntervalOperations] {atom : Atom} {Z : (point A).Lift}

abbrev modelTraceCondition (m : Model v o Z atom) :=
  diskTraceCondition stackGenerator m.chart

lemma modelTraceCondition_iff (m : Model v o Z atom)
    {r : CalibrationMap A s} {E : DiskHistory o F} (e : r.RealizesHistory E) :
    (modelTraceCondition m).allow (s.restrictSignatures (diskSignatures .bare)) E ↔
      Nonempty (StackComparison Z s r.diskHistory) :=
  m.aligned (Y := diskDecompositionChart v s E) r.diskHistory (diskComparison v s)
    (aligned_diskComparison v e)

end

end OAI.Geometry.Skein.SpatialAlgebra

/-! The placements after negative reflection agree, up to swap and height reflections. Hence the
*enhanced* square on binary operations. -/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing PhasedTangle Cylinder CylinderReparam CylinderMovie
open OAI.CategoryTheory.DG.MarkedDG (strict)
open DiskEnhancement

lemma rev_ports : InputPartition (fun (i : Bool) (_ : Unit) => !i) := by
  constructor
  · rintro ⟨_|_,_⟩ ⟨_|_,_⟩ <;> intro e <;> first | rfl | contradiction
  · exact fun i => ⟨⟨!i, ()⟩, Bool.not_not i⟩

lemma two_ports : InputPartition (fun (_ : Unit) (i : Bool) => i) :=
  ⟨by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl, fun i => ⟨⟨(), i⟩, rfl⟩⟩

section
variable {h : PhaseMode} {F : GlobalDiagram h} (s : IsLocal F)
variable {X Y : Bool → Manifold.Collars.CollaredPiece 2} {M N : Manifold.Collars.CollaredPiece 2}
variable {a : ∀ i, Background h (X i)} {b : ∀ i, Background h (Y i)} {c : Background h M}
  {d : Background h N}

lemma upside_down (f : Insertion a c) (g : Insertion b d)
    (p : ∀ i, PhasedTangle.Unary (a (!i)) (b i)) (q : PhasedTangle.Unary c d)
    (sq : q.subst a two_ports (fun _ => f) = g.subst a rev_ports p) :
    s.pair f ≫ strict (push F q) =
      (strict (push F (p true)) ⊗ₘ strict (push F (p false))) ≫
        (β_ _ _).hom ≫ s.pair g := by
  rw [← s.insertionMultimap_pair, ← s.insertionMultimap_pair]
  apply Multimap.pair_ext
  intro V x y
  have e := congrArg s.insertionMultimap sq
  rw [s.insertionMultimap_post, s.insertionMultimap_subst] at e
  rw [V.map_comp, V.map_comp, V.map_comp, V.map_tensor, V.flip,
    Multimap.binary_eval, Multimap.binary_eval,
    ← Multimap.post_eval, e, Multimap.subst_eval]
  congr 1
  rw [← s.insertionMultimap_push, ← s.insertionMultimap_push, Multimap.unary_eval, Multimap.unary_eval]
  funext i
  cases i <;> rfl

end

namespace ReflectedStack

variable [IntervalOperations]

abbrev HalfBalanced : Prop :=
  ∀ x y z (a : DecoratedTangle (boundaryPair x y).signature) (b : DecoratedTangle
      (boundaryPair y z).signature),
    (concat a b rfl .half).mirror =
      concat b.mirror a.mirror rfl .half

abbrev stacking (x y z : FrameRow) :=
  joinOp (e := boundaryPair x y) (d := boundaryPair y z) rfl .half

variable (x y z : FrameRow)

abbrev down (i : Bool) :=
  (inputs (boundaryPair x y) (boundaryPair y z) i).opposite

def step :
    ∀ i, PhasedTangle.Unary (down x y z (!i)) (inputs (boundaryPair z y) (boundaryPair y x) i) :=
  Bool.rec (boundaryPair y z).flip (boundaryPair x y).flip

abbrev reflectedComposite :=
  (boundaryPair x z).flip.subst (down x y z) two_ports (fun _ => (stacking x y z).opposite)

abbrev reversedComposite :=
  (stacking z y x).subst (down x y z) rev_ports (step x y z)

lemma placement (i : Bool) :
    ((reflectedComposite x y z).placements i).f = ((reversedComposite x y z).placements i).f := by
  unfold reflectedComposite reversedComposite
  erw [Insertion.placements_subst _ _ two_ports _ () i]
  change flipBand Manifold.Collars.planeDisk ∘ ((stacking x y z).placements i).f = _
  cases i
  · erw [Insertion.placements_subst _ _ rev_ports _ true ()]
    change _ = ((stacking z y x).placements true).f ∘ flipBand Manifold.Collars.planeDisk
    erw [(joinSpec ..).placeL, (joinSpec ..).placeR]
    funext z
    refine Prod.ext rfl (Subtype.ext ?_)
    change - (-(1/2) + 1/2 * z.2.val) = 1/2 + 1/2 * (-z.2.val)
    ring

  · erw [Insertion.placements_subst _ _ rev_ports _ false ()]
    change _ = ((stacking z y x).placements false).f ∘ flipBand Manifold.Collars.planeDisk
    erw [(joinSpec ..).placeR, (joinSpec ..).placeL]
    funext z
    refine Prod.ext rfl (Subtype.ext ?_)
    change - (1/2 + 1/2 * z.2.val) = -(1/2) + 1/2 * (-z.2.val)
    ring

lemma balanced (h : HalfBalanced) (u : ∀ i, DecoratedTangle (down x y z i)) :
    (reflectedComposite x y z).insert u = (reversedComposite x y z).insert u := by
  let v : ∀ i, DecoratedTangle (inputs (boundaryPair x y) (boundaryPair y z) i) :=
    fun i => decoratedTangleBack _ (u i)
  change ((stacking x y z).insert v).mirror = (stacking z y x).insert _
  refine Eq.trans ?_ ((h x y z (v false) (v true)).trans ?_)
  · apply congrArg DecoratedTangle.mirror; apply congrArg (stacking x y z).insert
    funext i; cases i <;> rfl
  · apply congrArg (stacking z y x).insert
    funext i; cases i <;> rfl

lemma return_eq (h : HalfBalanced) : reflectedComposite x y z = reversedComposite x y z := by
  refine Insertion.unphased_ext (placement x y z) (funext fun u => ?_)
  have e :=
    congrArg DecoratedTangle.tangle (balanced x y z h (fun i => unphasedDecoratedTangle _ (u i)))
  rw [Insertion.underlying_insert, Insertion.underlying_insert] at e
  exact e

variable {F : GlobalDiagram .bare} (s : IsLocal F)

lemma balanced_cities (h : HalfBalanced) :
    s.pair (stacking x y z).opposite ≫ strict (push F (boundaryPair x z).flip) =
      (strict (push F (boundaryPair x y).flip) ⊗ₘ strict (push F (boundaryPair y z).flip)) ≫
      (β_ _ _).hom ≫ geometricStack s z y x :=
  upside_down s (stacking x y z).opposite (stacking z y x) (step x y z) (boundaryPair x z).flip
    (return_eq x y z h)

end ReflectedStack

end

end OAI.Geometry.Skein.SpatialAlgebra

/-!
## Reflecting `StackComparison`

The enhanced vertical-stack compatibility of a negative arrow.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing PhasedTangle Cylinder CylinderReparam CylinderMovie
open DiskEnhancement

variable [IntervalOperations] {A : CylinderAlgebra .bare} {g : Reflection A} {Z : (point A).Lift}
variable {F G : GlobalDiagram .bare} (s : IsLocal F) (t : IsLocal G)

namespace ReflectedStack
open OAI.CategoryTheory.DG.MarkedDG (strict opp)
open Functor.LaxMonoidal

variable (u : ReflectedMap F G) (x y z : FrameRow)

abbrev entry :=
  strict (u.flip (boundaryPair x y).signature)

abbrev exit (G : GlobalDiagram .bare) (x y : FrameRow) :=
  strict (push G (boundaryPair x y).flip)

def reflectionMap : GeometricCell F x y ⟶ opp.obj (GeometricCell G y x) :=
  entry u x y ≫ opp.map (exit G x y)

lemma slant_square (h : HalfBalanced) :
    geometricStack s x y z ≫ reflectionMap u x z =
      (reflectionMap u x y ⊗ₘ reflectionMap u y z) ≫
      μ opp _ _ ≫ opp.map ((β_ _ _).hom ≫ geometricStack t z y x) := by
  unfold reflectionMap entry exit
  change s.pair (stacking x y z) ≫ _ = _
  erw [← assoc, u.pair s t (stacking x y z), assoc, assoc,
    ← opp.map_comp, balanced_cities x y z t h,
    opp.map_comp, ← μ_natural_assoc,
    ← assoc, tensorHom_comp_tensorHom]

  rfl

variable {s t}
variable {r : CalibrationMap A s} {v : CalibrationMap A t}
variable (d : CommutesWithReflection g r v u)

omit [IntervalOperations] in

lemma slant_over (d : CommutesWithReflection g r v u) :
    (reflectionMap u x y).cohomology ≫ CohomologyCat.opp.map (v.diskHistory y x) =
      r.diskHistory x y ≫ reflection g x y := by
  let e := boundaryPair x y
  change _ = inv (r.fiberMap e.signature) ≫
      g.surface e.signature ≫ CohomologyCat.opp.map (A.unary e.flip)
  unfold reflectionMap entry exit
  rw [MarkedDG.comp_cohomology, MarkedDG.cohomology_opp, CohomologyCat.strict_cohomology,
      CohomologyCat.strict_cohomology]
  change (u.mirrorAt e.signature ≫ CohomologyCat.opp.map (CohomologyCat.Q.map (push G e.flip))) ≫
      CohomologyCat.opp.map (inv (v.fiberMap e.rev.signature)) = _
  rw [assoc, IsIso.eq_inv_comp, ← assoc, d, assoc,
    ← Functor.map_comp, ← Functor.map_comp,
    ← assoc (v.fiberMap _), ← v.signal, assoc, IsIso.hom_inv_id, comp_id]

variable (p : StackComparison Z t v.diskHistory) (w : ReversalLift g Z)

def reflectedMap (x y : FrameRow) : GeometricCell F x y ⟶ Z.cat x y :=
  have := w.iso x y
  reflectionMap u x y ≫ opp.map (p.step y x) ≫ inv (w.turn x y)

lemma rise_turn (x y : FrameRow) :
    reflectedMap u p w x y ≫ w.turn x y =
      reflectionMap u x y ≫ opp.map (p.step y x) := by
  have := w.iso x y
  rw [reflectedMap, assoc, assoc, IsIso.inv_hom_id, comp_id]

include d in
lemma rise_over (x y : FrameRow) :
    (reflectedMap u p w x y).cohomology ≫ (Z.cell x y).link.hom = r.diskHistory x y := by
  have h : (w.turn x y).cohomology ≫ CohomologyCat.opp.map (Z.cell y x).link.hom =
      (Z.cell x y).link.hom ≫ reflection g x y := w.over x y
  have := w.iso x y
  have : IsIso (w.turn x y).cohomology :=
    inferInstanceAs (IsIso (MarkedDG.cohomology.map _))
  have : IsIso ((Z.cell x y).link.hom ≫ reflection g x y) := by
    rw [← h]
    infer_instance
  have : IsIso (reflection g x y) :=
    IsIso.of_isIso_comp_left (Z.cell x y).link.hom _
  rw [← cancel_mono (reflection g x y), assoc, ← h,
    ← assoc, ← MarkedDG.comp_cohomology, rise_turn, MarkedDG.comp_cohomology,
    MarkedDG.cohomology_opp, assoc, ← Functor.map_comp, p.over,
    slant_over u x y d]

lemma rise_square (s : IsLocal F) (h : HalfBalanced) (x y z : FrameRow) :
    geometricStack s x y z ≫ reflectedMap u p w x z =
      (reflectedMap u p w x y ⊗ₘ reflectedMap u p w y z) ≫ Z.mul x y z := by
  have := w.iso x z
  rw [← cancel_mono (w.turn x z), assoc, rise_turn,
    assoc, ← w.square,
    ← assoc (reflectedMap _ _ _ _ _ ⊗ₘ _), ← assoc (reflectedMap _ _ _ _ _ ⊗ₘ _),
    tensorHom_comp_tensorHom, rise_turn, rise_turn]
  rw [← assoc, slant_square s t _ _ _ _ h,
    assoc, assoc, ← Functor.map_comp, assoc, p.square]
  rw [← tensorHom_comp_tensorHom, assoc, assoc, μ_natural_assoc,
    ← Functor.map_comp, BraidedCategory.braiding_naturality_assoc]

include d p w in
lemma nonempty_stackComparison (h : HalfBalanced) : Nonempty (StackComparison Z s r.diskHistory) := by
  have o := rise_over u d p w
  have obj (x y) : (reflectedMap u p w x y).obj = id := by
    have e := congrArg (fun f => f.obj)
      (o x y)
    have m : (r.diskHistory x y).obj = id :=
      congrArg (fun f => f.obj) (IsIso.inv_hom_id (r.fiberMap (boundaryPair x y).signature))
    rw [CohomologyCat.comp_obj, (Z.cell x y).label, m] at e
    exact e
  refine ⟨⟨_, o, rise_square u p w s h, obj, fun x y => ?_⟩⟩
  have : IsIso ((reflectedMap u p w x y).cohomology ≫ (Z.cell x y).link.hom) := by rw [o]; unfold CalibrationMap.diskHistory; infer_instance
  have : IsIso (reflectedMap u p w x y).cohomology :=
    IsIso.of_isIso_comp_right _ (Z.cell x y).link.hom
  exact ((MarkedDG.cohomology_qff_iff _).mp (CohomologyCat.qff_of_iso _)).isIso
    (by rw [obj]; exact Function.bijective_id)

end ReflectedStack

end

end OAI.Geometry.Skein.SpatialAlgebra

/-! `CommutesWithReflection` reflection action on good histories. -/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing PhasedTangle Cylinder CylinderReparam CylinderMovie
open DiskEnhancement

attribute [local instance] DGCat.relativeDK

section
variable {h : PhaseMode} {A : CylinderAlgebra h} {F : GlobalDiagram h} {s : IsLocal F}
  {P : Topology.Prism}

namespace CalibrationMap
variable (o : SpatialAlgebra.PrismExtension A) (r : CalibrationMap A s)

def ofComparison (a : Color (diskSignatures h) P) :
    o.mat a.out ⟶ (SpatialAlgebra.fiber F a.out).asBimoduleObject :=
  o.extendCalibration s r.cylinderMap a.out

instance (a : Color (diskSignatures h) P) : IsIso (ofComparison o r a) :=
  (o.liftMap_ff s.prismExtension r.cylinderMap a.out P.point (r.fullyFaithfulOnDisks _)).isIso
    Function.bijective_id

private def trace : SpatialAlgebra.PointComparison o (enhancedFamily (diskDiagram F)) :=
  PointComparison.of
    (fun a => CohomologyCat.Q.map (restrictFiber F a) ≫ inv (ofComparison o r a))
    (fun a n => congrArg (fun f => f.obj n.out)
      (IsIso.hom_inv_id (ofComparison o r a)))
    (fun _ => by infer_instance)

@[reassoc] private lemma trace_ofComparison (a : Color (diskSignatures h) P) :
    (trace o r).link a ≫ ofComparison o r a =
      CohomologyCat.Q.map (restrictFiber F a) := by
  rw [trace, PointComparison.link_of, assoc, IsIso.inv_hom_id, comp_id]
  · exact fun a n => congrArg (fun f => f.obj n.out)
      (IsIso.hom_inv_id (ofComparison o r a))
  · intros; infer_instance

def history : DiskHistory o F where
  toPointComparison := trace o r
  pull a k := by
    change (MarkedDG.strict (fiberPull (diskDiagram F) a k)).cohomology ≫ _ = _
    erw [← cancel_mono (ofComparison o r (a.pull k)), assoc, trace_ofComparison,
      CohomologyCat.strict_cohomology, ← Functor.map_comp, restrictFiber_pull, assoc,
      ofComparison, ← o.extendCalibration_pull s r.cylinderMap a.out k, trace_ofComparison_assoc,
      ← Functor.map_comp]
  accurate := by
    intro _ a b f
    change CohomologyCat.Q.map (fiberUnary (diskDiagram F) f) ≫ (trace o r).link b =
      (trace o r).link a ≫ _
    erw [← cancel_mono (ofComparison o r b), assoc, trace_ofComparison,
      ← Functor.map_comp, restrictFiber_unary, assoc,
      ofComparison, ← o.extendCalibration_unary s r.cylinderMap f.out, trace_ofComparison_assoc,
      ← Functor.map_comp]

lemma receives_history : r.RealizesHistory (history o r) := by
  intro P a p
  change ((trace o r).link a ≫ o.eval a.out p) ≫ r.cylinderMap.surface trivial = _
  erw [assoc, ← o.extendCalibration_sample s r.cylinderMap, trace_ofComparison_assoc, ← Functor.map_comp]
  rfl

lemma iso_fall [DiskLifting] (b : Background h diskCylinder) :
    IsIso (r.fiberMap b.opposite) := by
  by_cases hh : Possible b
  · obtain ⟨c, f, g, d, e⟩ := reflectEnvelope_peak b hh
    have : IsIso (push F g) :=
      ⟨push F f, by rw [← push_nest, e, push_self], by rw [← push_nest, d, push_self]⟩
    have : IsIso (A.unary g) := by
      change IsIso (CylinderAlgebraAction.unary A g)
      exact ⟨CylinderAlgebraAction.unary A f,
        by rw [← CylinderAlgebraAction.unary_nest,e,CylinderAlgebraAction.unary_self],
        by rw [← CylinderAlgebraAction.unary_nest,d,CylinderAlgebraAction.unary_self]⟩
    exact r.iso_shift (by infer_instance) g
  · have ff : CohomologyCat.QuasiFullyFaithful (r.fiberMap b.opposite) :=
      fun x => (hh ⟨decoratedTangleBack b x⟩).elim
    exact ff.isIso Function.bijective_id

end CalibrationMap

variable {U : Signatures h} {T : Decorations U} {o : SpatialAlgebra.PrismExtension A}

def TraceCondition.label (c : TraceCondition o T) :
    MarkingSystem (C := SpatialAlgebra.Diagram T) IsLocal where
  Tag X s := c.AdmissibleHistory ⟨X, s⟩
  Preserved f _ _ a b := a.history.PreservedBy b.history f
  id_tag _ := History.PreservedBy.id _
  comp_tag _ _ := History.PreservedBy.comp
  src {x y hy f} w b hx := by
    let g : (⟨x, hx⟩ : LocalDiagrams T) ⟶ ⟨y, hy⟩ := ⟨f, w⟩
    exact ⟨_, (TraceCondition.pullArrow g b).down, fun _ h => TraceCondition.below ⟨h⟩
        (TraceCondition.pullArrow g b)⟩

  tgt {x y hx f} w a hy := by
    let g : (⟨x, hx⟩ : LocalDiagrams T) ⟶ ⟨y, hy⟩ := ⟨f, w⟩
    exact ⟨_, (TraceCondition.sends g a).down, fun _ h => TraceCondition.above ⟨h⟩
        (TraceCondition.sends g a)⟩

end

variable [IntervalOperations] {A : CylinderAlgebra .bare} {o : SpatialAlgebra.PrismExtension A}
variable {v : CouponArray.ArrayAction} {Z : (point A).Lift} {atom : CouponArray.Atom}
variable (m : Model v o Z atom)

def reflectedTrace : MarkingSystem (C := GlobalDiagram .bare) GeneratedLocal :=
  (modelTraceCondition m).label.pullback (restrictSignatures _) (homotopical_restrictSignatures _)
    (fun _ h => h.isLocal.restrictSignatures _)

lemma connected_reflectedTrace (e : ZigzagEquivalence (restrictToDisk .bare)) :
    DiagramConnected (modelTraceCondition m).Solutions → DiagramConnected
      (reflectedTrace m).Space :=
  ((modelTraceCondition m).label.hushed_pullback _ _ _ e).mpr

variable {m} {F G : GlobalDiagram .bare} {s : GeneratedLocal F} {t : GeneratedLocal G}

abbrev liftHistory (a : (reflectedTrace m).Tag F s) : DiskHistory o F :=
  TraceCondition.AdmissibleHistory.history a

variable (l : HasUniqueExtension A)

def calibrationOfLift (a : (reflectedTrace m).Tag F s) : CalibrationMap A s.isLocal :=
  (l.existsUnique_calibration (liftHistory a) s.isLocal).choose

lemma calibrationOfLift_receives (a : (reflectedTrace m).Tag F s) :
    (calibrationOfLift l a).RealizesHistory (liftHistory a) :=
  (l.existsUnique_calibration (liftHistory a) s.isLocal).choose_spec.1

lemma calibrationOfLift_unique (a : (reflectedTrace m).Tag F s) (r : CalibrationMap A s.isLocal)
    (h : r.RealizesHistory (liftHistory a)) : calibrationOfLift l a = r :=
  ((l.existsUnique_calibration (liftHistory a) s.isLocal).choose_spec.2 _ h).symm

lemma calibrationOfLift_diskHistory (a : (reflectedTrace m).Tag F s) :
    Nonempty (StackComparison Z s.isLocal (calibrationOfLift l a).diskHistory) :=
  (modelTraceCondition_iff m (calibrationOfLift_receives l a)).mp
    (TraceCondition.AdmissibleHistory.proof a)

lemma preserved_iff (f : F ⟶ G) (a : (reflectedTrace m).Tag F s) (b : (reflectedTrace m).Tag G t) :
    (reflectedTrace m).Preserved f a b ↔ (calibrationOfLift l a).Agrees (calibrationOfLift l b) f :=
  (CalibrationMap.agrees_iff f (calibrationOfLift_receives l a)
      (calibrationOfLift_receives l b)).symm

variable {g : Reflection A} [DiskLifting] (b : StableUnderReflection)

lemma exists_tag_twiceReversed (p : IsInvolutive g) (w : ReversalLift g Z)
    (h : ReflectedStack.HalfBalanced) (a : (reflectedTrace m).Tag F s) :
    ∃ c : (reflectedTrace m).Tag _ (b.reflectGeneratedLocal s),
      CommutesWithReflection g (calibrationOfLift l c) (calibrationOfLift l a) (invert F) := by
  obtain ⟨r, d⟩ :=
    over_mirror g (b.reflectGeneratedLocal s).isLocal (calibrationOfLift l a) (calibrationOfLift l a).iso_fall (invert F) p
  have k := ReflectedStack.nonempty_stackComparison (invert F) d (calibrationOfLift_diskHistory l a).some w h
  have j : r.RealizesHistory (r.history o) := r.receives_history o
  let c : (reflectedTrace m).Tag _ (b.reflectGeneratedLocal s) :=
    ⟨_, (modelTraceCondition_iff m j).mpr k⟩
  refine ⟨c, ?_⟩
  rw [calibrationOfLift_unique l c r j]
  exact d

variable (m)

lemma exists_traceInvolution (p : IsInvolutive g) (w : ReversalLift g Z) (h : ReflectedStack.HalfBalanced) :
    ∃ z : (reflectedTrace m).Involution (reflect _) (fun s => b.reflectGeneratedLocal s),
      ∀ {F s} (a : (reflectedTrace m).Tag F s),
        CommutesWithReflection g (calibrationOfLift l (z.turn a)) (calibrationOfLift l a)
          (invert F) := by
  choose turn d using (fun {F s} (a : (reflectedTrace m).Tag F s) =>
    exists_tag_twiceReversed l b p w h a)
  refine ⟨⟨turn, ?_, ?_⟩, d⟩
  · intro F G s t f a c _ e
    rw [preserved_iff l] at e ⊢
    exact CommutesWithReflection.preserves (d a) (d c) l _ f (by simp [invert]) e
  · intro F s a
    rw [preserved_iff l]
    exact CommutesWithReflection.doubles (d a) (d (turn a)) p _ (by simp [invert])

/-- A `PhasePair` giving the bare part of a solution. -/
structure ReflectedExtension (g : Reflection A) where
  phasePair : PhasePair
  reflectionData : phasePair.Reflection
  diskGenerated : phasePair.DiskGenerated
  etch : CalibrationMap A (phasePair.isLocal .bare)
  diskHistory : StackComparison Z (phasePair.isLocal .bare) etch.diskHistory
  diskComparison : FamilyComparison (phasePair.isLocal .bare) m.chart.image
  mirror : CommutesWithReflection g etch etch (reflectionData.mirror .bare).hom

variable [HasCofFactorization DGCat] [Limits.HasColimitsOfSize.{0, 0} DGCat]

include b l in
lemma celebrates (p : IsInvolutive g) (w : ReversalLift g Z) (h : ReflectedStack.HalfBalanced)
    (j : DensityExtension .lifted) (e : ZigzagEquivalence (restrictToDisk .bare))
    (hf : DiagramConnected (modelTraceCondition m).Solutions) (r : HasReflectedLift.{0}) :
    Nonempty (ReflectedExtension m g) := by
  obtain ⟨z, d⟩ := exists_traceInvolution m l b p w h
  obtain ⟨S, R, E, a, inv⟩ := r j b (reflectedTrace m) z (connected_reflectedTrace m e hf)
  have k := nonempty_familyComparison (S.isLocal _) m.recognizable (TraceCondition.AdmissibleHistory.proof a)
  refine ⟨⟨S, R, E, calibrationOfLift l a, (calibrationOfLift_diskHistory l a).some, k.some, ?_⟩⟩
  rw [preserved_iff l] at inv
  exact CommutesWithReflection.pre (d a) l _ (comp_id _) inv

end

end OAI.Geometry.Skein.SpatialAlgebra
