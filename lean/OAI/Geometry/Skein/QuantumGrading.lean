import OAI.CategoryTheory.DG.ActiveInclusions
import OAI.CategoryTheory.DG.CoconeRestriction
import OAI.CategoryTheory.DG.RepDiagram
import OAI.Geometry.Skein.CupDescent.PathDiagrams
import OAI.Geometry.Skein.DualityTests
import OAI.Geometry.Skein.FramedFamily.FrameIsotopy

/-!
The quantum grading on the diagram of boundary operations is computed from the contributions of its
inputs.
-/

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open OAI.CategoryTheory.DG.RoofComparison

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

section
variable {J : Type*} [Category* J] [HasProjections J] {R : J ⥤ J} {p q : DualityTest R}

lemma DualityTest.ext (pit : p.src = q.src) (pot : p.tgt = q.tgt)
    (base : p.base = q.base) (pos : p.positiveMap = q.positiveMap)
    (stack : HEq p.arrow q.arrow) (seed : HEq p.pointMap q.pointMap)
    (plus : HEq p.plus q.plus) (minus : HEq p.minus q.minus) :
    p = q := by
  rcases p with ⟨⟨_, _, _, _, _, _, _⟩, _, _, _, _⟩
  rcases q with ⟨⟨_, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only at *
  subst_vars
  rfl

lemma DualityTest.seed_heq (e : p = q) (X : SplitDiagram J DGCat) :
    HEq (p.evalDiagram X).basepoint (q.evalDiagram X).basepoint := by subst e; rfl

lemma DualityTest.stack_heq (e : p = q) (X : SplitDiagram J DGCat) :
    HEq (p.evalDiagram X).arrow (q.evalDiagram X).arrow := by subst e; rfl

lemma DualityTest.split_heq (e : p = q) (X : SplitDiagram J DGCat) :
    HEq (X.split p.cuts) (X.split q.cuts) := by subst e; rfl

end

abbrev pairingDiagram (E : UnframedDiagram h Y) :=
  (pathEmbeddingFamily h Y).pathDiagramFamily ((realizeUnspacedS h Y).pullObj E)

namespace ReversalTest
open OAI.CategoryTheory.DG.PathColor hiding Diagram

variable (Y)

abbrev includeSingleton (i : I) :=
  pathEmbedding h Y i ⋙ realizeUnspaced h Y

lemma includeSingleton_preservesCuts (i : I) : PreservesCuts (includeSingleton (h := h) Y i) :=
  (pathEmbeddingS h Y i).comp (realizeUnspacedS h Y)

variable (i : I) (s : OAI.CategoryTheory.DG.PathColor.SingleEdge (SurfacePoints h (Y i)))

abbrev unframedData : UnframedTest h Y :=
  { s.pointedCospan.into (includeSingleton_preservesCuts Y i) with
    positiveMap := (includeSingleton Y i).obj ((plus _).obj s.vertexString)
    plus := (includeSingleton Y i).map (toPlus s.vertexString)
    minus := (includeSingleton Y i).map (toMinus s.vertexString)
    cuts := (includeSingleton_preservesCuts Y i).cuts (double_cuts _) }

private lemma orbit {x y : SpacedLabels h Y} (f : x ⟶ y) :
    (eraseSpacing h Y).map ((realizeSpaced h Y).map f) = (realizeUnspaced h Y).map
      ((forgetSpacing h Y).map f) := by
  have k := CategoryTheory.Functor.congr_hom (realize_forgetSpacing h Y) f
  erw [eqToHom_refl, eqToHom_refl, id_comp, comp_id] at k
  exact k

lemma sink_dualityData :
    (dualityData Y i s).singletonTest.forgetFraming = unframedData Y i s := by
  let x := PointedCospan.cospan Y i s
  refine DualityTest.ext rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · exact heq_of_eq ((orbit Y x.arrow).trans
      (congrArg (realizeUnspaced h Y).map (PointedCospan.forgetSpacing_concatMap Y i s)))
  · exact heq_of_eq ((orbit Y x.pointMap).trans
      (congrArg (realizeUnspaced h Y).map (PointedCospan.forgetSpacing_unitMap Y i s)))
  · exact heq_of_eq ((orbit Y _).trans
      (congrArg (realizeUnspaced h Y).map (PointedCospan.forgetSpacing_left Y i s)))
  · exact heq_of_eq ((orbit Y _).trans
      (congrArg (realizeUnspaced h Y).map (PointedCospan.forgetSpacing_right Y i s)))

abbrev framedTest (B : FramedDiagram h Y) : PointedTarget :=
  (dualityData Y i s).representableTest B

abbrev forgetfulTest (E : UnframedDiagram h Y) : PointedTarget :=
  (unframedData Y i s).evalDiagram E

lemma seed (E : UnframedDiagram h Y) :
    (framedTest Y i s (below.obj E)).basepoint = (forgetfulTest Y i s E).basepoint :=
  eq_of_heq (DualityTest.seed_heq (sink_dualityData Y i s) E)

lemma stack (E : UnframedDiagram h Y) :
    (framedTest Y i s (below.obj E)).arrow = (forgetfulTest Y i s E).arrow :=
  eq_of_heq (DualityTest.stack_heq (sink_dualityData Y i s) E)

lemma split (E : UnframedDiagram h Y) :
    (below.obj E).split (dualityData Y i s).cuts =
      E.split (unframedData Y i s).cuts :=
  eq_of_heq (DualityTest.split_heq (sink_dualityData Y i s) E)

variable {Y} {B : FramedDiagram h Y} {E : UnframedDiagram h Y}

def testMap (f : B ⟶ below.obj E) :
    PointedTarget.Map (framedTest Y i s B) (forgetfulTest Y i s E) where
  src := f.app (dualityDiagram Y i s).src
  tgt := f.app (dualityDiagram Y i s).tgt
  preservesPoint := (((dualityDiagram Y i s).map f).preservesPoint).trans (seed Y i s E)
  comm := ((dualityDiagram Y i s).map f).comm.trans
    (congrArg (f.app (dualityDiagram Y i s).src ≫ ·) (stack Y i s E))

end ReversalTest

variable {W : FramedDiagram h Y}

abbrev CommonTarget.bridge {t : ComparisonSpan W} (k : CommonTarget t) :=
  stagePairingDiagram h Y k.negativeMap k.positiveMap

namespace SingletonTest

variable {t : ComparisonSpan W}

variable (p : SingletonTest h Y) (B : FramedDiagram h Y)

abbrev forwardObject (d : (p.evalDiagram B).src.Obj) := ((B.split p.cuts).obj d).1

abbrev reverseObject (d : (p.evalDiagram B).src.Obj) := ((B.split p.cuts).obj d).2

variable (k : CommonTarget t) (d : (p.evalDiagram t.B).src.Obj)

abbrev targetCategory := (below.obj k.T).obj p.positiveMap

abbrev start : (p.targetCategory k).Obj :=
  (k.left.app p.positiveMap).obj (p.reverseObject t.B d)

abbrev targetObject : (p.targetCategory k).Obj :=
  (k.right.app p.positiveMap).obj (p.forwardObject t.B d)

abbrev Matches {g : W ≅ reverseFramed.obj W} (b : CompatibleComparison t g)
    (d : (p.evalDiagram t.B).src.Obj) :=
  b.link.relation (x := p.positiveMap) (p.reverseObject t.B d) (p.forwardObject t.B d)

end SingletonTest

namespace UnframedTest

variable {t : ComparisonSpan W}
    (p : UnframedTest h Y) (k : CommonTarget t) (d : (p.evalDiagram t.E).src.Obj)

abbrev targetCategory := k.T.obj p.positiveMap

abbrev start : (p.targetCategory k).Obj :=
  (k.negativeMap.app p.positiveMap).obj ((t.E.split p.cuts).obj d).2

abbrev targetObject : (p.targetCategory k).Obj :=
  (k.positiveMap.app p.positiveMap).obj ((t.E.split p.cuts).obj d).1

end UnframedTest
namespace SingletonTest

open MonoidalCategory
variable {t : ComparisonSpan W}
    (p : SingletonTest h Y) (k : CommonTarget t) (d : (p.evalDiagram t.B).src.Obj)

abbrev imageObject : (p.forgetFraming.evalDiagram t.E).src.Obj := (t.forgetMap.app p.src).obj d

lemma forgetFraming_start :
    p.forgetFraming.start k (p.imageObject (t := t) d) = p.start k d :=
  congrArg (fun z => (k.negativeMap.app p.forgetFraming.positiveMap).obj z.2)
    (DGCat.obj_congr (t.forgetMap.split p.cuts) d)

lemma forgetFraming_targetObject :
    p.forgetFraming.targetObject k (p.imageObject (t := t) d) = p.targetObject k d :=
  congrArg (fun z => (k.positiveMap.app p.forgetFraming.positiveMap).obj z.1)
    (DGCat.obj_congr (t.forgetMap.split p.cuts) d)

end SingletonTest

namespace ReversalTest

variable {t : ComparisonSpan W} (k : CommonTarget t) (i : I)
  (s : PathColor.SingleEdge (SurfacePoints h (Y i)))

abbrev imageObject (d : (framedTest Y i s t.B).src.Obj) : (pairingDiagram t.E).Source i s :=
  (testMap i s t.forgetMap).src.obj d

abbrev imageClass {d : (framedTest Y i s t.B).src.Obj} (m : (framedTest Y i s t.B).PointedHom d) :
    (pairingDiagram t.E).PointedHom i s (imageObject (t := t) i s d) :=
  (testMap i s t.forgetMap).send rfl m

lemma start (d : (framedTest Y i s t.B).src.Obj) :
    k.bridge.start i s (imageObject (t := t) i s d) =
      (dualityData Y i s).singletonTest.start k d := by
  have e := split Y i s t.E
  exact (congrArg (fun z => (k.negativeMap.app (unframedData Y i s).positiveMap).obj (Prod.snd z))
    (DGCat.obj_congr e.symm (imageObject (t := t) i s d))).trans
    ((dualityData Y i s).singletonTest.forgetFraming_start k d)

lemma targetObject (d : (framedTest Y i s t.B).src.Obj) :
    k.bridge.stop i s (imageObject (t := t) i s d) =
      (dualityData Y i s).singletonTest.targetObject k d := by
  have e := split Y i s t.E
  exact (congrArg (fun z => (k.positiveMap.app (unframedData Y i s).positiveMap).obj (Prod.fst z))
    (DGCat.obj_congr e.symm (imageObject (t := t) i s d))).trans
    ((dualityData Y i s).singletonTest.forgetFraming_targetObject k d)

abbrev ComparisonIso (d : (framedTest Y i s t.B).src.Obj) :=
  CategoryTheory.BigradedDG.Morita.CohomologyIso ((dualityData Y i s).singletonTest.targetCategory
      k).marked.dg
    (k.bridge.start i s (imageObject (t := t) i s d))
    (k.bridge.stop i s (imageObject (t := t) i s d))

end ReversalTest

open ReversalTest

namespace CompatibleComparison

variable [CylinderReparam.IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
    {t : ComparisonSpan (framedDiagram Y F)} (b : CompatibleComparison t (mirrorIso Y r))

def CompatiblePathway {K : PathRepFunctor} (c : CupCap.CupSystem r)
    (w : b.bridge.RepComparison K (boundaryDegree h Y)) : Prop :=
  ∀ i s (d : (framedTest Y i s t.B).src.Obj) (m : (framedTest Y i s t.B).PointedHom d),
    (dualityData Y i s).MirrorPair t.main d →
    (dualityData Y i s).RepresentsCup t.main d c m →
    ∃ j : ComparisonIso b.toCommonTarget i s d,
      (dualityData Y i s).singletonTest.Matches b d (ArrowUnit.ofIso j) ∧
      b.bridge.Represents w i s (imageObject i s d) (imageClass i s m) (GrassmannH.pure j.val)

def HasCompatiblePathway (c : CupCap.CupSystem r) (K : PathRepFunctor) : Prop :=
  ∃ w : b.bridge.RepComparison K (boundaryDegree h Y), b.CompatiblePathway c w

end CompatibleComparison

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra CylinderReparam CupCap

def ProducesComparisons (K : PathRepFunctor) : Prop :=
  ∀ {I : Type} {h : PhaseMode} (Y : I → Manifold.Collars.OrientedManifold 2)
    {F : GlobalDiagram h} (_ : IsLocal F) (r : Mirror F) [IntervalOperations] (c : CupSystem r),
    ∃ t : ComparisonSpan (framedDiagram Y F), t.CofibrantPresentation ∧
      ∃ b : CompatibleComparison t (mirrorIso Y r), b.PreservesCupClasses c ∧
        b.HasCompatiblePathway c K

structure ComparisonProvider where
  pairingDiagram : PathRepFunctor
  cups : CoconeRestrictions pairingDiagram
  compatibleCupAction : cups.CompatibleAction
  producesComparisons : ProducesComparisons pairingDiagram

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {W : FramedDiagram h Y}

lemma ComparisonSpan.CofibrantPresentation.kReady {t : ComparisonSpan W}
    (h : t.CofibrantPresentation) :
    t.E.SegalCof :=
  ⟨fun _ _ _ _ _ d => DGCat.DKEquivalence.morita (h.segal d),
      fun _ _ _ a r e => h.underlyingCofibrant.insertion a r e⟩

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open _root_.CategoryTheory

variable {I : Type}

structure QuantumGrading (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) where
  grading : AdditiveWeight (UnspacedBoundaries h Y)
  singleton_val {P : Topology.Prism} (a : MirrorComparison.Color h Y P) :
    grading.val ((eraseSpacing h Y).obj (MirrorComparison.singleton a)) = weight a
  includeSingleton_val (i : I) (x : VertexString (SurfacePoints h (Y i))) :
    grading.val ((ReversalTest.includeSingleton Y i).obj ((PathColor.plus _).obj x)) = x.endpointShift EnhancedSewing.positiveCount

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cylinder
open FramedFamily OAI.Topology.AffinePlot PhasedTangle EnhancedSewing TangleCategory Set Filter
  Function
open Manifold.Gluing

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

private theorem isotopy_positive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : Cell s)
    {a b : E → Frame Y.toOpenManifold} {c : E} {L : Set Y.X}
    {g : E × ℝ → Diffeo Y.toOpenManifold Y.toOpenManifold}
    (k : FamilyIsotopy Y.toOpenManifold s c a b L g) (q : E) (hq : q ∈ s) :
    Manifold.Orientation.PreservesOrientation Y.orientation Y.orientation (g (q, 1)) := by
  obtain ⟨_, -, fle, he⟩ := cover_finite hs k.smoothDiffeoFamily
  obtain ⟨p, hp, hq⟩ := mem_iUnion₂.mp (he.symm.subset hq)
  let r (t : ℝ) := (q, Real.smoothTransition t)
  have m (t : ℝ) : r t ∈ p.v ×ˢ Icc 0 1 :=
    ⟨hq, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have sR (t : R.X) : SmoothAt R ((vec E).prod R) r t :=
    (smoothAt_const (B := vec E) q).pair
      (show SmoothAt R R Real.smoothTransition t from
        smoothAt_of_global Real.smoothTransition.contDiff.contMDiff t)
  have p0 : Manifold.Orientation.PreservesOrientation Y.orientation Y.orientation (g (r 0)) := by
    have e : r 0 = (q,0) := by simp [r]
    rw [e, show (g (q, 0) : Y.X → Y.X) = id from funext (k.start q)]
    exact .identity _
  rw [← show r 1 = (q, 1) from by simp [r]]
  refine Manifold.Orientation.PreservesOrientation.along (P := R) (fun t => g (r t))
    (show IsPreconnected (univ : Set ℝ) from isPreconnected_univ)
    ?_ (fun _ _ _ => localDiffeoAt_diffeo ..) (mem_univ _) (mem_univ _) p0
  intro t _ x
  have fl : SmoothDiffeoFamily R Y.toOpenManifold Y.toOpenManifold univ (g ∘ r) t :=
    (fle p hp _ (m t)).reparam (sR t).smoothGermWithin trivial (.of_forall m)
  exact ((fl x).smoothAt univ_mem).atPoint

theorem EndpointFamily.positiveCount_eq {P : Topology.Prism} (pin : EndpointFamily h Y P)
    (p q : P) :
    Cylinder.positiveCount Y (pin.p p) = Cylinder.positiveCount Y (pin.p q) := by
  obtain ⟨ρ, hρ⟩ := exists_retract P.cell.nonempty
  have k : ∀ᶠ u in cover P.s,
      BoundaryFamilyOn (vec P.E) u.v (pin.get ∘ ρ) := by
    have h := pin.piecewiseSmooth
    unfold BoundaryPlot at h
    filter_upwards [h] with u hu
    rw [show u.i = fun x : u.v => ρ x from funext fun x => (hρ (u.i x)).symm] at hu
    exact .of_family hu
  obtain ⟨_, _, g, hg⟩ := familyIsotopy (A := Y.toOpenManifold)
    (w := fun x => (pin.p (ρ x)).w) P.cell
    (k.mono fun _ w => w.spots) p.prop
  let e : Manifold.Collars.OrientedEmbedding Y Y :=
    ⟨g (q.val, 1), isotopy_positive P.cell hg q q.prop, (g _).injective⟩
  have k : (DisjointPlacements.single e).Sets (fun _ => pin.p (ρ p)) (pin.p (ρ q)) :=
    ⟨fun _ => hg.stop q q.prop,
     fun {y} h => (h (mem_iUnion.mpr ⟨(), (g _).surjective y⟩)).elim⟩
  rw [← hρ p, ← hρ q]
  simpa only [Fintype.sum_unique] using k.positiveCount_eq.symm

end Cylinder

namespace MirrorComparison
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder CupDescent
open _root_.CategoryTheory

namespace QuantumDegree

/-! Through a `Composition`, the sum of the weights of exactly the variables used is the output
weight. -/

variable {h : PhaseMode} {X : Manifold.Collars.OrientedManifold 2} {P Q : Topology.Prism}

def headCount (a : EndpointFamily h X P) : ℤ := Cylinder.positiveCount X (a.p P.point)

def headDifference (a : BoundaryPrism h X P) : ℤ := headCount a.s - headCount a.t

lemma headDifference_pull (r : Q ⟶ P) (a : BoundaryPrism h X P) :
    headDifference (a.pull r) = headDifference a :=
  congrArg₂ (· - ·)
    (a.s.positiveCount_eq (r Q.point) P.point)
    (a.t.positiveCount_eq (r Q.point) P.point)

variable {I : Type} {Y : I → Manifold.Collars.OrientedManifold 2}

lemma headCount_tile (a : ∀ i, EndpointFamily h (Y i) P) (x : InputRect P Y X) :
    headCount (InputRect.endpointFamily a x) = headCount (a x.i) :=
  positiveCount_pushConfig (x.box.placementPrism.atPt _) ((a x.i).p P.point)

lemma headCount_walk [DecidableEq I]
    (a b : ∀ i, EndpointFamily h (Y i) P)
    {u v : EndpointFamily h X P} {l : List (InputRect P Y X)}
    (hw : ComposableAlong (InputRect.endpointFamily a) (InputRect.endpointFamily b) u l v)
    (hn : (InputRect.order l).Nodup) :
    headCount u - headCount v =
      ∑ i ∈ (InputRect.order l).toFinset, (headCount (a i) - headCount (b i)) := by
  induction l generalizing u with
  | nil =>
    have eu : u = v := hw
    simp [InputRect.order, eu]
  | cons x l ih =>
    obtain ⟨rfl, hw⟩ := hw
    have two := List.nodup_cons.mp (show (x.i :: InputRect.order l).Nodup from hn)
    have mem : x.i ∉ (InputRect.order l).toFinset := by simpa using two.1
    rw [show InputRect.order (x :: l) = x.i :: InputRect.order l from rfl,
      List.toFinset_cons, Finset.sum_insert mem, ← ih hw two.2,
      headCount_tile, headCount_tile, sub_add_sub_cancel]

lemma headDifference_take [Fintype I] {a : ∀ i, BoundaryPrism h (Y i) P}
    {b : BoundaryPrism h X P} {m} (t : Composition m a b) :
    headDifference b = ∑ i, t.used.indicator (fun j => headDifference (a j)) i := by
  classical
  have e : headDifference b =
      ∑ i ∈ t.order.toFinset, headDifference (a i) :=
    headCount_walk (fun i => (a i).s) (fun i => (a i).t) t.composableAlong t.fit.distinct
  rw [e]
  refine Eq.trans (Finset.sum_congr (g := t.used.indicator (fun i => headDifference (a i))) rfl ?_)
    ?_
  · intro i hi
    rw [Set.indicator_of_mem]
    exact List.mem_toFinset.mp hi
  · refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    apply Set.indicator_of_notMem
    exact fun h => hi (List.mem_toFinset.mpr h)

/-! The weight at each target slot is the sum over its entire preimage. Thus the total weight at
the target is the source weight on the live slots, giving additivity for cuts and invariance
on active arrows. -/

abbrev positions (x : UnspacedBoundaries h Y) := x.fiber.obj.Pos

def contribution (x : UnspacedBoundaries h Y) (i : positions x) :=
  headDifference (x.fiber.obj.color i).x

def total (x : UnspacedBoundaries h Y) := ∑ i, contribution x i

lemma contribution_arrow {x y : UnspacedBoundaries h Y} (f : x ⟶ y) (j : positions y) :
    contribution y j = ∑ i : positions x,
      ({k : positions x | slotMap f k = some j} : Set _).indicator (contribution x) i := by
  let a (i : positions x) := (x.fiber.obj.color i).x.pull f.base.unop
  let b := (y.fiber.obj.color j).x
  let t : Composition .unspaced a b := IndexedBoundary.read (f.fiber.hom.term j)
  have sw : ({k : positions x | slotMap f k = some j} : Set _) = t.used :=
    Set.ext fun i => TermContext.slotMap_some_iff f.fiber.hom i j
  have wt : contribution x = fun i => headDifference (a i) :=
    funext fun i => (headDifference_pull f.base.unop (x.fiber.obj.color i).x).symm
  rw [sw, wt]
  exact headDifference_take t

lemma total_arrow {x y : UnspacedBoundaries h Y} (f : x ⟶ y) :
    total y = ∑ i : positions x,
      (show Set (positions x) from live f).indicator (contribution x) i := by
  unfold total
  simp_rw [contribution_arrow f]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ live f
  · rw [Set.indicator_of_mem hi]
    obtain ⟨j, r⟩ := hi
    rw [Finset.sum_eq_single (show positions y from j)]
    · apply Set.indicator_of_mem; exact r
    · intro j' _ ne
      apply Set.indicator_of_notMem
      intro r'
      exact ne (Option.some.inj (Eq.trans (Eq.symm r') r))
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [Set.indicator_of_notMem hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    apply Set.indicator_of_notMem
    exact fun h => hi ⟨j, h⟩

def grading (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :
    AdditiveWeight (UnspacedBoundaries h Y) where
  val := total
  active {x y f} hf := by
    rw [total_arrow f]
    exact Finset.sum_congr rfl fun i _ =>
      (Set.indicator_of_mem (show i ∈ live f from hf i) _).symm
  blank hb := Finset.sum_eq_zero fun i _ => (hb.false i).elim
  split {x y z p q} h := by
    rw [total_arrow p, total_arrow q, ← Finset.sum_add_distrib, h.compl]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ live p
    · rw [Set.indicator_of_mem hi, Set.indicator_of_notMem (s := (live p)ᶜ) (fun h => h hi),
          add_zero]
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_mem (s := (live p)ᶜ) hi, zero_add]

private lemma telescope {n : ℕ} (w : Fin (n+1) → ℤ) :
    ∑ i : Fin n, (w i.castSucc - w i.succ) = w 0 - w (Fin.last n) := by
  rw [Finset.sum_sub_distrib]
  have e := (Fin.sum_univ_castSucc w).symm.trans (Fin.sum_univ_succ w)
  omega

end QuantumDegree

def quantumGrading {I : Type} (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :
    QuantumGrading h Y where
  grading := QuantumDegree.grading h Y
  singleton_val a :=
    Fintype.sum_unique
      (fun i : Fin 1 => QuantumDegree.contribution ((eraseSpacing h Y).obj (singleton a)) i)
  includeSingleton_val i x := QuantumDegree.telescope (fun j => EnhancedSewing.positiveCount (Y := Y i) (x.color j))

end MirrorComparison

end

end OAI.Geometry.Skein
