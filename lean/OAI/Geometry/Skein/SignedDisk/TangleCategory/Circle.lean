import OAI.Geometry.Skein.SignedDisk.Generators.Projection
import OAI.Geometry.Skein.SignedDisk.TangleCategory.FramedBraids
import OAI.Geometry.Skein.SignedDisk.WebSector.Circle
import OAI.Geometry.Skein.SignedDisk.Writhe.Splicing
import OAI.Geometry.Skein.WeightedTangle.CircleSplitting

/-!
The planar coloring test determines the object represented by a small circle with empty boundary.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open WeightedTangle WeightedTangle.Crossing WeightedTangle.DiskComparison PhasedTangle
open Set Function Manifold.Gluing
open OAI.Geometry.Skein.Projection.Braid (Diagram Crossing Realizes)
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory SignedDisk WebSector ResolutionCube MovieMap Skein
open OAI.Algebra.BigradedComplex
open OAI.Geometry.Skein.Lee.Diagram (OrientedBoundary Step Word)

variable {p q : OrderedConfig} {K : BallOperations} {T : TangleCategory.TangleOperations}
variable {V : TangleAction K T webSector}
variable {A : OrdinaryTheory} {ι : Type}

namespace EmptyBoundary
open Generators

abbrev emptySector := BoundaryData OrderedConfig.nil OrderedConfig.nil

lemma tint : emptySector = WeightedTangle.emptyBoundary Manifold.Collars.planeCylinder := by
  apply Background.unphased_ext
  let a : DecoratedTangle emptySector := unphasedDecoratedTangle emptySector SignedDisk.emptyTangle
  exact FramedFamily.spot_ext ((boundaryFrame_blank (a := a) rfl).trans
      (emptyTangle_boundaryFrame Manifold.Collars.planeCylinder).symm)

abbrev loop (a : DecoratedTangle emptySector) := tangleEquiv (wayOf a)

abbrev cord (a : DecoratedTangle emptySector) := (loop a).toTangle

variable {a b : DecoratedTangle emptySector}

open Projection

private lemma center (x : ℝ) {v} (m : (x, v) ∈ MovieMap.support (loop a).field) :
    x ∈ Ioo (-1) 1 := by
  have no : v ∉ MovieMap.support OrderedConfig.nil.orderedDiagram.ends.field := by
    rw [orderedDiagram_nil]
    exact fun h => h rfl
  obtain ⟨_, g, l, s⟩ := (loop a).tangleFamily.productEnds
  constructor
  · by_contra! k
    rw [← (loop a).lhs] at no
    exact no ((l 0 _ (k.trans_lt (neg_lt_neg g))).mem.mp m)
  · by_contra! k
    rw [← (loop a).rhs] at no
    exact no ((s 0 _ (g.trans_le k)).mem.mp m)

private lemma mark_eq :
    MovieMap.support (loop a).field = boxChart.map '' TangleCategory.support (frame a) := by
  change _ = _ '' TangleCategory.support (wayOf a).w
  rw [← strand_crop]
  ext ⟨t, v⟩
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := show v ∈ range plateCoords by rw [plateCoords_range]; exact (loop a).inDisk h
    exact ⟨(y, ⟨t, center t h⟩), (boxChart.crop_mark _ _).mpr h, rfl⟩
  · rintro ⟨z, h, e⟩
    rw [← e]
    exact (boxChart.crop_mark _ _).mp h

private lemma support_cord :
    TangleSupport (cord a) = boxChart.map '' TangleCategory.support (frame a) := by
  rw [← mark_eq]
  exact inter_eq_self_of_subset_left fun z h => Ioo_subset_Icc_self (center z.1 h)

private lemma bright (h : PlanarFraming (frame a)) : PlanarFramed (cord a) := by
  constructor
  · intro z m
    obtain ⟨y, n, rfl⟩ := (mark_eq (a := a)).subset m
    exact (h y n).1
  · intro z m
    obtain ⟨⟨y, t⟩, n, rfl⟩ := (mark_eq (a := a)).subset m
    have e : (loop a).field (t.val, plateCoords y) (0, 0, 1) = (1, 0) := by
      rw [← planeEquiv_vertical]
      rw [show vertical = FramedFamily.zip2 (0, 1) by ext i; fin_cases i <;> rfl]
      exact (strand_frame _ y t _ 0).trans (congrArg TangleCategory.planeEquiv (h _ n).2)
    change 0 < ((loop a).field (t.val, plateCoords y) (0, 0, 1)).1 ∧
      ((loop a).field (t.val, plateCoords y) (0, 0, 1)).2 = 0
    rw [e]
    exact ⟨zero_lt_one, rfl⟩

private abbrev coordinateChart := OrderedConfig.nil.orderedDiagram.boundary

private abbrev gauge := MovieMap.boundaryDegree coordinateChart

private lemma width_nil : coordinateChart.n = 0 := by
  unfold coordinateChart; rw [orderedDiagram_nil]; rfl

private lemma gauge_nil : gauge = 0 := by
  unfold gauge coordinateChart; rw [orderedDiagram_nil]; rfl

private lemma representsColorings (x : BoundaryWeb coordinateChart coordinateChart)
    (e : x.BinaryColoring ≃ C(TangleSupport (cord a), Bool)) :
    RepresentsColorings (cord a) x := by
  refine ⟨e, fun s => ⟨?_, ?_⟩⟩
  · rw [List.length_eq_zero_iff.mp ((leftBoundary_length s).trans EmptyBoundary.width_nil)]
    exact (List.length_eq_zero_iff.mp (List.length_ofFn.trans EmptyBoundary.width_nil)).symm
  · rw [List.length_eq_zero_iff.mp ((rightBoundary_length s).trans EmptyBoundary.width_nil)]
    exact (List.length_eq_zero_iff.mp (List.length_ofFn.trans EmptyBoundary.width_nil)).symm

private lemma isEmpty_support_cord (h : frame a = 0) : IsEmpty (TangleSupport (cord a)) :=
  ⟨by
    rintro ⟨z, m⟩
    rw [support_cord, h] at m
    obtain ⟨_, n, _⟩ := m
    exact n rfl⟩

private lemma empty_representsColorings (x : BoundaryWeb coordinateChart coordinateChart)
    [Unique x.BinaryColoring] (h : frame a = 0) :
    RepresentsColorings (cord a) x := by
  have := isEmpty_support_cord h
  refine representsColorings x ⟨fun _ => ContinuousMap.const _ false, fun _ => default,
    fun _ => Subsingleton.elim .., ?_⟩
  intro f
  exact ContinuousMap.ext (fun z => isEmptyElim z)

private lemma connected_representsColorings (y : BoundaryWeb coordinateChart coordinateChart)
    (f : y.BinaryColoring ≃ Bool)
    (h : IsConnected (TangleCategory.support (frame b))) :
    RepresentsColorings (cord b) y := by
  have k : IsConnected (TangleSupport (cord b)) := by
    rw [support_cord]
    exact h.image _ (FramedFamily.SmoothAt.global boxChart.smooth).continuous.continuousOn
  have := isConnected_iff_connectedSpace.mp k
  let z : TangleSupport (cord b) := Classical.ofNonempty
  refine representsColorings y (f.trans ⟨ContinuousMap.const _, fun g => g z, fun _ => rfl, ?_⟩)
  intro g
  exact ContinuousMap.ext (fun _ =>
    isPreconnected_univ.constant g.continuous.continuousOn trivial trivial)

private lemma exists_circleModel (c : BoundaryDegree) (z : c = 0) :
    ∃ (x y : Web c c) (_ : Unique x.BinaryColoring) (n : DotSite y),
      Bijective (n.read (X := Bool)) ∧
      (Realization.dotted x (fun i : Empty => i.elim)).AdmitsDelooping
        (Realization.dotted y (fun _ => n)) := by
  subst c
  exact Realization.Circle.pair

private lemma circleDecomposition {S : CategoryTheory.BigradedDG.Morita.BundledCategory}
    {x : S.Dotted Empty} {y : S.Dotted (Option Empty)}
    (h : x.AdmitsDelooping y) : CircleSummands x.obj y.obj := by
  obtain ⟨b⟩ := h
  refine ⟨_, _, _, _, b.u_gr, b.bot_gr, (CategoryTheory.BigradedDG.Morita.cohomComp_assoc ..).trans
      b.dottedComposite,
    b.top_gr, b.v_gr, b.dottedComposite, b.composite_zero, ?_, ?_⟩
  · rw [CategoryTheory.BigradedDG.Morita.cohomComp_assoc,
        ← CategoryTheory.BigradedDG.Morita.cohomComp_assoc (y.dot none), y.dot_sq, map_zero,
        LinearMap.zero_apply, map_zero]
  · rw [CategoryTheory.BigradedDG.Morita.cohomComp_assoc]; exact b.sum_eq_id

private lemma circleDecomposition_of {S : CategoryTheory.BigradedDG.Morita.BundledCategory}
    {x : S.Dotted Empty} {y : S.Dotted (Option Empty)}
    (h : x.AdmitsDelooping y) {u v} (l : S.Isomorphic x.obj u) (r : S.Isomorphic y.obj v) :
    CircleSummands u v := by
  have z :=
    circleDecomposition (h.shiftedIsomorphic (x.shiftedIsomorphic_along l.some.change)
        (y.shiftedIsomorphic_along r.some.change))
  exact z

variable (G : FramingComparison V) (H : DiskEquivalence V A)
include G H

private lemma empty_pure [BraidsAreBricks] (h : frame a = 0) :
    CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd
      (A.tangleObj a) := by
  have t : ∀ x, TransverseSlice (loop a).field x := by
    intro x v m
    rw [mark_eq, h] at m
    obtain ⟨_, n, _⟩ := m
    exact (n rfl).elim
  exact ((CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd.map_iff
        (H.comparison ⟨a⟩) (H.ff _ _ _)).mpr
    (G.braid_pure t)).iso (realization_like H a).some

variable [FramingLaws]

private lemma realizes_web (f : PlanarFraming (frame a))
    {x : BoundaryWeb coordinateChart coordinateChart} (g : RepresentsColorings (cord a) x) :
    (A.tangleCategory a).Isomorphic ((H.comparison ⟨a⟩).obj (Realization.webAtZero x))
      (A.tangleObj a) := by
  have d := bright f
  have e :=
    (loop a).hasBlackboardEnds.framingIndex_zero (fun p h => (d.2 p h).1) d.injectiveProjection.1
  obtain ⟨i⟩ := (planar _ d.injectiveProjection).2 x g
  have l :
      (webSector.field OrderedConfig.nil OrderedConfig.nil).Isomorphic (Realization.webAtZero x)
        (reducedTangle (loop a)) :=
    ⟨(CategoryTheory.TwistedComplex.componentIso reduceBase x).iso.trans (reduceIso i).symm⟩
  have k := G.tangleShift (wayOf a)
  rw [show (tangleEquiv (wayOf a)).framingIndex = 0 from e, neg_zero] at k
  exact ((l.trans ⟨k.iso⟩).map (H.comparison ⟨a⟩)).trans (realization_like H a)

private lemma circleSummands (e : frame a = 0) (h : IsConnected (TangleCategory.support (frame b)))
    (f : PlanarFraming (frame b)) :
    CircleSummands (A.tangleObj a) (A.tangleObj b) := by
  obtain ⟨x, y, _, _, bij, bloom⟩ := exists_circleModel gauge gauge_nil
  have fa : PlanarFraming (frame a) := by rw [e]; exact fun _ m => (m rfl).elim
  exact circleDecomposition_of (bloom.map (H.comparison ⟨a⟩))
    (realizes_web G H fa (empty_representsColorings x e))
    (realizes_web G H f (connected_representsColorings y (Equiv.ofBijective _ bij) h))

end EmptyBoundary

theorem pairedRealization [FramingLaws] [BraidsAreBricks] (G : FramingComparison V)
    (H : DiskEquivalence V A) :
    A.CircleSplitting := by
  have w :
      ∀ a : DecoratedTangle (WeightedTangle.emptyBoundary Manifold.Collars.planeCylinder), frame a = 0 →
        CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd
        (A.tangleObj a) ∧
      ∀ b : DecoratedTangle (WeightedTangle.emptyBoundary Manifold.Collars.planeCylinder), IsConnected (TangleCategory.support (frame b)) → PlanarFraming (frame b) →
      CircleSummands (A.tangleObj a) (A.tangleObj b) := by
    rw [← EmptyBoundary.tint]
    exact fun _ e => ⟨EmptyBoundary.empty_pure G H e, fun _ => EmptyBoundary.circleSummands G H e⟩
  have g := w (WeightedTangle.emptyTangle Manifold.Collars.planeCylinder) rfl
  exact ⟨g.1, g.2⟩

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
