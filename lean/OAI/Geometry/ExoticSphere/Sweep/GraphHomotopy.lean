import OAI.Geometry.ExoticSphere.Sweep.TransportSquare

/-!
Compose values on intervals with regular ends to evaluate a graph movie. Local comparison on
overlapping intervals proves invariance under deformation.
-/

/-! ## Dense cuts -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
  Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

attribute [local instance] midpointed

variable {Y : Manifold.Collars.OrientedManifold 2} {b : MarkedSurface Y}
  {g : FramedInsertion.Graph Y.toOpenManifold} {l m r t : OpenUnit}
  {M N : Manifold.Collars.CollaredPiece 2} {s : UnitWeightSite M} {s' : UnitWeightSite N}
  {v : OpenUnit → MountedWindow s b.cylinderSite} {w : OpenUnit → MountedWindow s' b.cylinderSite}

namespace RegularEnds

variable (i : RegularEnds b g l m) (j : RegularEnds b g m r)

lemma left (_i : RegularEnds b g l m) (j : RegularEnds b g m r) : Icc l m ⊆ Icc l r :=
  Icc_subset_Icc le_rfl j.le

include i j in
omit j in
lemma right (_j : RegularEnds b g m r) : Icc m r ⊆ Icc l r := Icc_subset_Icc i.le le_rfl

lemma chain (P : ∀ {l r : OpenUnit}, RegularEnds b g l r → Prop) (i : RegularEnds b g l r)
    (join : ∀ {x y z} (j : RegularEnds b g x y) (k : RegularEnds b g y z),
      Icc x z ⊆ Icc l r →
      P j → P k → P (j.merge k))
    (small : ∀ t ∈ Icc l r, ∃ U ∈ 𝓝 t, ∀ {x y} (j : RegularEnds b g x y),
      Icc x y ⊆ Icc l r → Icc x y ⊆ U → P j) : P i := by
  apply Topology.IntervalSubdivision.of_local (dense_regularSlice b g).denseRange_val
    (fun x y e => P ⟨e, x.prop, y.prop⟩)
    (a := ⟨_, i.low⟩) (b := ⟨_, i.high⟩) i.lt
  · exact fun _ _ _ _ _ e d => join _ _ (Icc_subset_Icc e d)
  · intro t ht
    obtain ⟨U, n, k⟩ := small t ht
    exact ⟨U, n, fun _ _ _ e d => k _ (Icc_subset_Icc e d)⟩

end RegularEnds

abbrev envelope (l r : OpenUnit) (v : OpenUnit → MountedWindow s b.cylinderSite) :
    Set (OpenUnit × Y.cylinder.inside.X) :=
  {z | z.1 ∈ Icc l r → z.2 ∈ range (v z.1).d.f}

lemma GraphSlab.contains_neighborhood_of_critical (h : GraphSlab g l r v) (ht : t ∈ Icc l r) {x}
    (hot : CriticalPoint g t x) :
    envelope l r v ∈ 𝓝 (t, x) :=
  eventually_nhdsWithin_iff.mp (h.juvenile.in_open ht (h.caught ht hot))

variable [CompactSpace Y.X]

structure CompactSlab (g : FramedInsertion.Graph Y.toOpenManifold) (l r : OpenUnit)
    (U : Set (OpenUnit × Y.cylinder.inside.X)) (v : OpenUnit → MountedWindow s b.cylinderSite) : Prop where
  stationarySlab : StationarySlab g l r v
  guardedWindow : GuardedWindow openUnitInterval (Icc l r) (b.frameWithBackground g) s b.cylinderSite (MountedWindow.d ∘ v)
  packed : CompactlyContained (Icc l r) (sole ∘ MountedWindow.d ∘ v) U

lemma AdmissibleGraph.exists_slab_in_nhds (sg : AdmissibleGraph b g) (hot : ¬ RegularTime g t)
    (U : Set (OpenUnit × Y.cylinder.inside.X))
    (near : ∀ x, CriticalPoint g t x → U ∈ 𝓝 (t, x)) :
    ∃ S ∈ 𝓝 t, ∀ {l r : OpenUnit}, RegularEnds b g l r → Icc l r ⊆ S →
      ∃ (N : Manifold.Collars.CollaredPiece 2) (q : UnitWeightSite N) (w : OpenUnit →
          MountedWindow q b.cylinderSite),
        CompactSlab g l r U w := by
  obtain ⟨S, n, k⟩ := GraphFamily.exists_stationaryWindow (D := GraphFamily.clock g) sg hot near

  refine ⟨S, n, ?_⟩
  intro l r i sub
  obtain ⟨N, q, d, h, p⟩ := k _ sub isCompact_Icc ⟨_, ⟨le_rfl, i.le⟩, i.low.regularTime⟩
  obtain ⟨w, c, rfl⟩ := h.stationaryExterior isCompact_Icc (nonempty_Icc.mpr i.le)
  exact ⟨N, q, w, c, h.guardedWindow, p⟩

variable {O : OrdinaryTheory} {T : TwistedTheory O} [HasMovieOperations] {K : BallOperations}
    {B : Graph.MovieEvaluation K O} {W : CollisionTransport T}

lemma CompactSlab.widen {U} (c : CompactSlab g l r U v)
    {i : RegularEnds b g l r} {u} (p : RepresentsSegment B W i c.stationarySlab.graphSlab u)
    {l' r'} (h : GraphSlab g l' r' w) (i' : Icc l r ⊆ Icc l' r')
    (e : U ⊆ envelope l' r' w) :
    RepresentsSegment B W i (h.sub i') u := by
  obtain ⟨L, k, eL, a, z⟩ := c.packed
  obtain ⟨_, d, lined⟩ :=
    MovingExterior.innerFamily (h.sub i') c.stationarySlab.graphSlab c.guardedWindow
    ⟨L, k, fun _ hx => e (eL hx) (i' (a _ hx)), a, z⟩
    isCompact_Icc (nonempty_Icc.mpr i.le)
  exact p.widen _ d lined

lemma AdmissibleGraph.two (sg : AdmissibleGraph b g) (B : Graph.MovieEvaluation K O)
    (W : CollisionTransport T)
    (i : RegularEnds b g l r) (h : GraphSlab g l r v) (k : GraphSlab g l r w) :
    ∃ u, RepresentsSegment B W i h u ∧ RepresentsSegment B W i k u := by
  refine RegularEnds.chain
    (fun {a c} j => ∀ (d : GraphSlab g a c v) (e : GraphSlab g a c w),
      ∃ u, RepresentsSegment B W j d u ∧ RepresentsSegment B W j e u)
    i ?_ ?_ h k
  · intro _ _ _ j z _ x y d e
    obtain ⟨_, d₁, e₁⟩ := x (d.sub (j.left z)) (e.sub (j.left z))
    obtain ⟨_, d₂, e₂⟩ := y (d.sub (j.right z)) (e.sub (j.right z))
    exact ⟨_, d₁.mul d₂ d, e₁.mul e₂ e⟩
  intro t ht
  by_cases hot : RegularTime g t
  · refine ⟨_, (open_regularTime g).mem_nhds hot, ?_⟩
    intro x y j _ c d e
    have f : RegularThroughout g x y := fun _ m => c m
    exact ⟨_, RepresentsSegment.regularThroughout B W j d f,
        RepresentsSegment.regularThroughout B W j e f⟩
  obtain ⟨S, n, z⟩ := sg.exists_slab_in_nhds hot _
    (fun _ m => inter_mem (h.contains_neighborhood_of_critical ht m) (k.contains_neighborhood_of_critical ht m))
  refine ⟨S, n, ?_⟩
  intro _ _ j inc c _ _
  obtain ⟨_, _, _, c⟩ := z j c
  obtain ⟨_, p⟩ := RepresentsSegment.stationarySlab B W j c.stationarySlab

  exact ⟨_, c.widen p h inc inter_subset_left, c.widen p k inc inter_subset_right⟩

inductive SegmentValue (B : Graph.MovieEvaluation K O) (W : CollisionTransport T) :
    ∀ {l r : OpenUnit}, RegularEnds b g l r → Arrow T.laurent b.cylinderSite → Prop
  | regularThroughout {l r : OpenUnit} (i : RegularEnds b g l r) (f : RegularThroughout g l r) :
      SegmentValue B W i (W.transportId (f.slicePath T.labels i))
  | stationary {M : Manifold.Collars.CollaredPiece 2} {s : UnitWeightSite M} {v : OpenUnit → MountedWindow s b.cylinderSite}
      {l r : OpenUnit} {i : RegularEnds b g l r} {u : _} (c : StationarySlab g l r v) :
      RepresentsSegment B W i c.graphSlab u → SegmentValue B W i u
  | join {l m r : OpenUnit} {i : RegularEnds b g l m} {j : RegularEnds b g m r} {u z : _} :
      SegmentValue B W i u → SegmentValue B W j z → SegmentValue B W (i.merge j) (z * u)

namespace SegmentValue

variable {i : RegularEnds b g l r} {u : Arrow T.laurent b.cylinderSite}

lemma route (p : SegmentValue B W i u) :
    u.Route (i.low.sliceTerm T.labels) (i.high.sliceTerm T.labels) := by
  induction p with
  | regularThroughout i f =>
    rw [← f.slicePath_lo _ i, ← f.slicePath_hi _ i]
    exact W.route_transportId _
  | stationary _ p => exact p.route
  | join _ _ x y => exact y.mul x

lemma representsSegment (p : SegmentValue B W i u) (sg : AdmissibleGraph b g)
    (h : GraphSlab g l r v) :
    RepresentsSegment B W i h u := by
  induction p with
  | regularThroughout i f => exact RepresentsSegment.regularThroughout B W i h f
  | stationary c p =>
    obtain ⟨_, q, k⟩ := sg.two B W _ c.graphSlab h
    rw [p.unique q c]
    exact k
  | @join _ _ _ j k _ _ _ _ x y =>
    exact (x (h.sub (j.left k))).mul (y (h.sub (j.right k))) h

lemma of_regularThroughout (p : SegmentValue B W i u) (f : RegularThroughout g l r) :
    u = W.transportId (f.slicePath T.labels i) := by
  induction p with
  | regularThroughout => rfl
  | stationary c p => exact p.unique (RepresentsSegment.regularThroughout B W _ c.graphSlab f) c
  | @join _ _ _ j k _ _ _ _ x y =>
    rw [f.run_split W j k (f.sub (j.left k)) (f.sub (j.right k))]
    exact congrArg₂ (· * ·) (y _) (x _)

lemma split (p : SegmentValue B W i u)
    (j : RegularEnds b g l m) (k : RegularEnds b g m r) :
    ∃ z d, SegmentValue B W j z ∧ SegmentValue B W k d ∧ u = d * z := by
  induction p with
  | regularThroughout i f =>
    exact ⟨_, _, .regularThroughout j _, .regularThroughout k _,
      f.run_split W j k (f.sub (j.left k)) (f.sub (j.right k))⟩
  | stationary c p =>
    obtain ⟨_, x⟩ := RepresentsSegment.stationarySlab B W j (c.sub (j.left k))
    obtain ⟨_, y⟩ := RepresentsSegment.stationarySlab B W k (c.sub (j.right k))
    exact ⟨_, _, .stationary (c.sub (j.left k)) x,
      .stationary (c.sub (j.right k)) y, p.unique (x.mul y c.graphSlab) c⟩

  | @join _ t _ a d _ _ p q x y =>
    rcases lt_trichotomy m t with lt|eq|gt
    · obtain ⟨_, _, r, s, rfl⟩ := x j ⟨lt, k.low, d.low⟩
      exact ⟨_, _, r, .join s q, (mul_assoc ..).symm⟩
    · cases eq
      exact ⟨_, _, p, q, rfl⟩
    · obtain ⟨_, _, r, s, rfl⟩ := y ⟨gt, d.low, k.low⟩ k
      exact ⟨_, _, .join p r, s, mul_assoc ..⟩

lemma unique (p : SegmentValue B W i u) (sg : AdmissibleGraph b g)
    {z} (q : SegmentValue B W i z) : u = z := by
  induction p generalizing z with
  | regularThroughout _ f => exact (q.of_regularThroughout f).symm
  | stationary c p => exact p.unique (q.representsSegment sg c.graphSlab) c
  | @join _ _ _ j k _ _ _ _ x y =>
    obtain ⟨_, _, r, s, rfl⟩ := q.split j k
    exact congrArg₂ (· * ·) (y s) (x r)

end SegmentValue

namespace AdmissibleGraph

variable (sg : AdmissibleGraph b g) (B : Graph.MovieEvaluation K O) (W : CollisionTransport T)

include sg in
lemma hasSegmentValue (i : RegularEnds b g l r) : ∃ u, SegmentValue B W i u := by
  refine RegularEnds.chain (fun j => ∃ u, SegmentValue B W j u) i
    (fun _ _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, .join p q⟩) ?_
  intro t _
  by_cases hot : RegularTime g t
  · exact ⟨_, (open_regularTime g).mem_nhds hot, fun _ _ c =>
      ⟨_, .regularThroughout _ (fun _ a => c a)⟩⟩
  obtain ⟨S, n, z⟩ := sg.exists_slab_in_nhds hot _ (fun _ _ => univ_mem)
  refine ⟨S, n, ?_⟩
  intro _ _ j _ c
  obtain ⟨_, _, _, k⟩ := z j c
  obtain ⟨_, p⟩ := RepresentsSegment.stationarySlab B W j k.stationarySlab
  exact ⟨_, .stationary k.stationarySlab p⟩

def evaluate (i : RegularEnds b g l r) := (sg.hasSegmentValue B W i).choose

lemma segmentValue (i : RegularEnds b g l r) : SegmentValue B W i (sg.evaluate B W i) :=
  (sg.hasSegmentValue B W i).choose_spec

lemma mul (i : RegularEnds b g l m) (j : RegularEnds b g m r) :
    sg.evaluate B W (i.merge j) = sg.evaluate B W j * sg.evaluate B W i :=
  (sg.segmentValue B W _).unique sg (.join (sg.segmentValue B W i) (sg.segmentValue B W j))

lemma representsSegment (i : RegularEnds b g l r) (h : GraphSlab g l r v) :
    RepresentsSegment B W i h (sg.evaluate B W i) :=
  (sg.segmentValue B W i).representsSegment sg h

lemma regularThroughout (i : RegularEnds b g l r) (f : RegularThroughout g l r) :
    sg.evaluate B W i = W.transportId (f.slicePath T.labels i) :=
  (sg.segmentValue B W i).of_regularThroughout f

end AdmissibleGraph
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
  Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

attribute [local instance] midpointed

abbrev vector (p q : ℝ) : ℝ → ℝ := AffineMap.lineMap p q

lemma vector_maps (p q) : MapsTo (vector p q) unitIntervalSet (uIcc p q) := by
  intro x hx
  rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  exact ⟨_, hx, rfl⟩

lemma vector_smoothAt (p q) : ∀ x, SmoothAt R R (vector p q) x := by
  have h : ContDiff ℝ ∞ (vector p q) := by
    rw [show vector p q = _ from funext (AffineMap.lineMap_apply_module p q)]
    exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  exact smoothAt_of_global h.contMDiff

lemma sweep_near {p : ℝ} {V : Set ℝ} (n : V ∈ 𝓝 p) :
    ∀ᶠ q in 𝓝 p, uIcc p q ⊆ V :=
  ordConnectedComponent_mem_nhds.mpr n

variable {Y : Manifold.Collars.OrientedManifold 2} {b : MarkedSurface Y}
  {g : FramedInsertion.Graph Y.toOpenManifold}
    {w : GraphHomotopy R Y} {l m r t : OpenUnit} {p q : ℝ}

abbrev GraphHomotopy.arc (w : GraphHomotopy R Y) (p q) :=
  w.comp (vector_smoothAt p q)

lemma arc_zero (w : GraphHomotopy R Y) (p q) : (w.arc p q).g (0 : ℝ) = w.g p :=
  congrArg w.g (AffineMap.lineMap_apply_zero (P1 := ℝ) p q)

lemma arc_one (w : GraphHomotopy R Y) (p q) : (w.arc p q).g (1 : ℝ) = w.g q :=
  congrArg w.g (AffineMap.lineMap_apply_one (P1 := ℝ) p q)

variable [CompactSpace Y.X]

lemma commonRegularSlice_arc (fine : RegularSlice b (w.g p) t) :
    ∀ᶠ q in 𝓝 p, CommonRegularSlice b (w.arc p q) t :=
  let n : ∀ᶠ x in 𝓝 p, RegularSlice b (w.g x) t :=
    ((continuous_id.prodMk (continuous_const (y := t))).tendsto p).eventually
      (GraphFamily.regularSlice_nhds (D := w.graphFamily) fine)
  (sweep_near n).mono fun _ h _ m => h (vector_maps _ _ m)

lemma commonRegularEnds_arc (i : RegularEnds b (w.g p) l r) :
    ∀ᶠ q in 𝓝 p, CommonRegularEnds b (w.arc p q) l r :=
  ((commonRegularSlice_arc i.low).and (commonRegularSlice_arc i.high)).mono fun _ h => ⟨i.lt, h.1,
      h.2⟩

variable {O : OrdinaryTheory} {T : TwistedTheory O} [HasMovieOperations] {K : BallOperations}
    (B : Graph.MovieEvaluation K O) (W : CollisionTransport T)

def InvariantAlongFamily (b : MarkedSurface Y) (w : GraphHomotopy R Y) (l r : OpenUnit) :=
  ∃ i : CommonRegularEnds b w l r,
    ∀ (s : AdmissibleGraph b (w.g (0 : ℝ))) (t : AdmissibleGraph b (w.g (1 : ℝ))),
      TransportSquare W i.low i.high
        (s.evaluate B W (i.regularEnds zero01)) (t.evaluate B W (i.regularEnds one01))

lemma InvariantAlongFamily.mul {B : Graph.MovieEvaluation K O} {W : CollisionTransport T}
    (a : InvariantAlongFamily B W b w l m) (c : InvariantAlongFamily B W b w m r) :
    InvariantAlongFamily B W b w l r := by
  obtain ⟨i, h⟩ := a
  obtain ⟨j, k⟩ := c
  refine ⟨⟨i.lt.trans j.lt, i.low, j.high⟩, fun s t => ?_⟩

  rw [s.mul B W (i.regularEnds zero01) (j.regularEnds zero01),
    t.mul B W (i.regularEnds one01) (j.regularEnds one01)]
  exact (h s t).mul (k s t)

lemma InvariantAlongFamily.regularThroughout (i : CommonRegularEnds b w l r)
    (h : ∀ q ∈ unitIntervalSet, RegularThroughout (w.g q) l r) :
    InvariantAlongFamily B W b w l r := by
  refine ⟨i, fun s t => ?_⟩
  rw [s.regularThroughout B W _ (h _ zero01), t.regularThroughout B W _ (h _ one01)]
  exact TransportSquare.regularThroughout W i h

lemma InvariantAlongFamily.stationary (i : CommonRegularEnds b w l r)
    {M : Manifold.Collars.CollaredPiece 2} {s : UnitWeightSite M}
    {v : ℝ × OpenUnit → MountedWindow s b.cylinderSite} (h : StationaryHomotopy w unitIntervalSet l r v) :
    InvariantAlongFamily B W b w l r :=
  ⟨i, fun s t => TransportSquare.stationaryHomotopy h i (s.representsSegment B W _ _)
      (t.representsSegment B W _ _)⟩

theorem local_invariantAlongFamily (s : AdmissibleGraph b (w.g p))
    (i : RegularEnds b (w.g p) l r) :
    ∀ᶠ q in 𝓝 p, InvariantAlongFamily B W b (w.arc p q) l r := by
  refine RegularEnds.chain (fun {x y} _ => ∀ᶠ q in 𝓝 p, InvariantAlongFamily B W b (w.arc p q) x y)
    i
    (fun _ _ _ a c => (a.and c).mono fun _ z => z.1.mul z.2) ?_
  intro t _
  by_cases hot : RegularTime (w.g p) t
  · obtain ⟨V, n, U, u, h⟩ :=
      mem_nhds_prod_iff.mp (GraphFamily.regularTime_nhds (D := w.graphFamily) (p := (p, t)) hot)
    refine ⟨U, u, ?_⟩

    intro x y j _ inc
    filter_upwards [sweep_near n, commonRegularEnds_arc j] with q hq k
    exact .regularThroughout B W k (fun z hz a ha =>
      @h (vector p q z, a) ⟨hq (vector_maps _ _ hz), inc ha⟩)
  let : SecondCountableTopology (R.prod openUnitInterval).X :=
    inferInstanceAs (SecondCountableTopology (ℝ × OpenUnit))
  let : T2Space (R.prod openUnitInterval).X :=
    inferInstanceAs (T2Space (ℝ × OpenUnit))
  obtain ⟨S, ns, g⟩ :=
    GraphFamily.exists_stationaryWindow (D := w.graphFamily) (p := (p, t)) s hot
      (fun _ _ => univ_mem)
  obtain ⟨V, n, U, u, h⟩ := mem_nhds_prod_iff.mp ns
  refine ⟨U, u, ?_⟩
  intro x y j _ inc
  filter_upwards [sweep_near n, commonRegularEnds_arc j] with q hq k
  have m : (p, x) ∈ uIcc p q ×ˢ Icc x y := ⟨left_mem_uIcc, le_rfl, j.le⟩
  have compact : IsCompact (uIcc p q ×ˢ Icc x y) :=
    isCompact_uIcc.prod isCompact_Icc
  obtain ⟨_, _, _, c, _⟩ := g _ ((prod_mono hq inc).trans h) compact ⟨_, m, j.low.regularTime⟩
  obtain ⟨_, d, _⟩ := c.stationaryExterior compact ⟨_, m⟩
  exact .stationary B W k (StationaryHomotopy.comp d (vector_smoothAt p q) (vector_maps p q))

section
omit [HasMovieOperations]

structure MovieInterval (g : FramedInsertion.Graph Y.toOpenManifold) (l r : OpenUnit) : Prop where
  lt : l < r
  low : Before g l
  high : After g r

omit [CompactSpace Y.X] in
lemma MovieInterval.regularEnds (b : MarkedSurface Y) (h : MovieInterval g l r) :
    RegularEnds b g l r :=
  ⟨h.lt, h.low.blank.regularSlice b, h.high.blank.regularSlice b⟩

lemma snap_movieInterval (g : FramedInsertion.Graph Y.toOpenManifold) :
    ∃ l r, MovieInterval g l r :=
  let ⟨l, r, _, _, a, c, d⟩ := time_bracket g midTime midTime
  ⟨l, r, a, c, d⟩

abbrev MarkedSurface.dot (b : MarkedSurface Y) (X : Labels) :=
  ClosedTerm.of X (g := True) b.wire

lemma Blank.sliceTerm_eq_empty (h : Blank g t) (b : MarkedSurface Y) (X : Labels) :
    (h.regularSlice b).sliceTerm X = b.dot X :=
  congrArg (ClosedTerm.of X) (h.sliceObject b)

lemma Blank.sliceTerm (h : Blank g t) (b : MarkedSurface Y) (X : Labels) :
    sliceTerm X b g t = (b.dot X).allowCollisions := by
  rw [(h.regularSlice b).sliceTerm_eq, h.sliceTerm_eq_empty]

lemma CommonRegularSlice.blank (c : CommonRegularSlice b w t)
    (h : ∀ q ∈ unitIntervalSet, Blank (w.g q) t) :
    W.transportId (c.step T.labels) = T.laurent.idArrow (b.dot T.labels) := by
  have e : c.step T.labels = TermPath.const 0 1 (b.dot T.labels) :=
    TermPath.ext (funext fun q => (h _ q.prop).sliceTerm b T.labels)
  rw [e, Transport.transportId_const]

end

namespace AdmissibleGraph

variable (sg : AdmissibleGraph b g)

lemma route_of_interval (h : MovieInterval g l r) :
    (sg.evaluate B W (h.regularEnds b)).Route (b.dot T.labels) (b.dot T.labels) := by
  have k := (sg.segmentValue B W (h.regularEnds b)).route
  rwa [h.low.blank.sliceTerm_eq_empty, h.high.blank.sliceTerm_eq_empty] at k

lemma value_of_emptySlices (i : RegularEnds b g l r) (h : ∀ t ∈ Icc l r, Blank g t) :
    sg.evaluate B W i = T.laurent.idArrow (b.dot T.labels) := by
  have f : RegularThroughout g l r := fun _ m => ((h _ m).regularSlice b).regularTime
  have e : f.slicePath T.labels i = TermPath.const 0 1 (b.dot T.labels) :=
    TermPath.ext (funext fun q => (h _ (affineTime_mem i.le q)).sliceTerm b T.labels)
  rw [sg.regularThroughout B W i f, e, Transport.transportId_const]

lemma extend (h : MovieInterval g l r) {x y} (k : MovieInterval g x y) (a : x < l) (d : r < y) :
    sg.evaluate B W (k.regularEnds b) = sg.evaluate B W (h.regularEnds b) := by
  have i : RegularEnds b g x l := ⟨a, (k.regularEnds b).low, (h.regularEnds b).low⟩
  have j : RegularEnds b g r y := ⟨d, (h.regularEnds b).high, (k.regularEnds b).high⟩
  have z := sg.route_of_interval B W h
  rw [sg.mul B W (i.merge (h.regularEnds b)) j, sg.mul B W i (h.regularEnds b),
    sg.value_of_emptySlices B W i (fun _ e => (h.low.mono e.2).blank),
    ← z.1, Interpretation.mul_idArrow,
    sg.value_of_emptySlices B W j (fun _ e => (h.high.mono e.1).blank),
    ← z.2, Interpretation.idArrow_mul]

lemma evaluate_independent (h : MovieInterval g l r) {x y} (k : MovieInterval g x y) :
    sg.evaluate B W (h.regularEnds b) = sg.evaluate B W (k.regularEnds b) := by
  obtain ⟨a, c, x', y', w, u, v⟩ := time_bracket g (min l x) (max r y)
  have m : MovieInterval g a c := ⟨w, u, v⟩
  obtain ⟨ax, bx⟩ := lt_min_iff.mp x'
  obtain ⟨ay, by'⟩ := max_lt_iff.mp y'
  exact (sg.extend B W h m ax ay).symm.trans (sg.extend B W k m bx by')

def total :=
  sg.evaluate B W ((snap_movieInterval g).choose_spec.choose_spec.regularEnds b)

lemma total_eq (h : MovieInterval g l r) : sg.total B W = sg.evaluate B W (h.regularEnds b) :=
  sg.evaluate_independent B W (snap_movieInterval g).choose_spec.choose_spec h

lemma route : (sg.total B W).Route (b.dot T.labels) (b.dot T.labels) :=
  sg.route_of_interval B W (snap_movieInterval g).choose_spec.choose_spec

end AdmissibleGraph

abbrev ValuesAgree (b : MarkedSurface Y) (g h : FramedInsertion.Graph Y.toOpenManifold) :=
  ∀ (s : AdmissibleGraph b g) (t : AdmissibleGraph b h),
    s.total B W = t.total B W

lemma InvariantAlongFamily.valuesAgree {B : Graph.MovieEvaluation K O} {W : CollisionTransport T}
    (a : InvariantAlongFamily B W b w l r) (k : ∀ q ∈ unitIntervalSet, MovieInterval (w.g q) l r) :
    ValuesAgree B W b (w.g (0 : ℝ)) (w.g (1 : ℝ)) := by
  obtain ⟨i, h⟩ := a
  intro s t
  have e := h s t
  unfold TransportSquare at e
  rwa [← s.total_eq B W (k _ zero01),
    ← t.total_eq B W (k _ one01),
    i.high.blank W (fun _ m => (k _ m).high.blank),
    ← (s.route B W).2, Interpretation.idArrow_mul,
    i.low.blank W (fun _ m => (k _ m).low.blank),
    ← (t.route B W).1, Interpretation.mul_idArrow] at e

lemma local_valuesAgree (s : AdmissibleGraph b (w.g p)) :
    ∀ᶠ q in 𝓝 p, ValuesAgree B W b (w.g p) (w.g q) := by
  obtain ⟨V, c, n⟩ := exists_compact_mem_nhds p
  obtain ⟨l, r, _, _, lt, z⟩ := time_bracket_family w.smooth c midTime midTime
  have k (x) (m : x ∈ V) : MovieInterval (w.g x) l r :=
    ⟨lt, (z x m).1, (z x m).2⟩
  filter_upwards [local_invariantAlongFamily B W s ((k _ (mem_of_mem_nhds n)).regularEnds b),
    sweep_near n] with q h m
  have e := h.valuesAgree (fun _ y => k _ (m (vector_maps _ _ y)))
  rwa [arc_zero, arc_one] at e

theorem GraphHomotopy.valuesAgree (w : GraphHomotopy R Y) {s : Set ℝ} (c : IsPreconnected s)
    (suit : ∀ x ∈ s, AdmissibleGraph b (w.g x)) (hp : p ∈ s) (hq : q ∈ s) :
    ValuesAgree B W b (w.g p) (w.g q) := by
  refine c.induction₂' (fun x y => ValuesAgree B W b (w.g x) (w.g y)) ?_ ?_ hp hq
  · exact fun x hx => eventually_nhdsWithin_of_eventually_nhds
      ((local_valuesAgree B W (suit x hx)).mono fun _ h => ⟨h, fun _ _ => (h _ _).symm⟩)

  · exact fun _ y _ _ hy _ h k _ _ =>
      (h _ (suit y hy)).trans (k _ _)

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
