import OAI.Geometry.ExoticSphere.Sweep.GraphHomotopy

/-!
Transport graph movies through an oriented product chart and compare regularity and evaluation in
the two coordinate systems.
-/

/-! ## Product coordinates -/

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

variable {Y Z : Manifold.Collars.OrientedManifold 2} {b : MarkedSurface Y} {c : MarkedSurface Z}
    {g : FramedInsertion.Graph Y.toOpenManifold} {t l r : OpenUnit}

structure GraphPlacement (b : MarkedSurface Y) (c : MarkedSurface Z) where
  op : Unary b.tint c.tint
  base : Diffeo Y.toOpenManifold Z.toOpenManifold
  band : Diffeo openBand openBand
  axis : frameMap op = Prod.map base band
  sends : applyUnary op b.act = c.act

namespace GraphPlacement

lemma make [Nonempty Y.X] [Nonempty Z.X]
    (F : Unary b.tint c.tint) (sends : applyUnary F b.act = c.act)
    (f : Y.X → Z.X) (k : Band → Band) (axis : frameMap F = Prod.map f k)
    (bi : Bijective (frameMap F)) :
    ∃ P : GraphPlacement b c, P.op = F := by
  let z : Band := ⟨0, by constructor <;> norm_num⟩
  let : Nonempty Band := ⟨z⟩
  rw [axis] at bi
  obtain ⟨bf, bk⟩ := Prod.map_bijective.mp bi
  have h (x : Y.X) (s : Band) :
      LocalDiffeoAt Y.toOpenManifold Z.toOpenManifold f x ∧ LocalDiffeoAt openBand openBand k s :=
    by
      apply localDiffeoAt_factors (A := Y.toOpenManifold) (C := Z.toOpenManifold) (B := openBand)
        (D := openBand) (x := (x, s))
      rw [← axis]
      exact place_here (F.placements ()) _
  exact ⟨⟨F,
    IsLocalDiffeomorph.diffeomorphOfBijective (fun x => (h x z).1) bf,
    IsLocalDiffeomorph.diffeomorphOfBijective (fun s => (h (Classical.ofNonempty) s).2) bk,
    axis, sends⟩, rfl⟩

variable (P : GraphPlacement b c)

abbrev e : Embedding Y.cylinder Z.cylinder := P.op.placements ()

lemma prod_eq : P.e.f = Prod.map P.base P.band := P.axis

lemma surj : Surjective P.e.f := by
  rintro ⟨x, t⟩
  obtain ⟨x, rfl⟩ := P.base.surjective x
  obtain ⟨t, rfl⟩ := P.band.surjective t
  exact ⟨(x, t), congrFun P.prod_eq _⟩

include P in
lemma big : NondegenerateInput Y.cylinder Z.cylinder := by
  intro _
  rcases isEmpty_or_nonempty Z.cylinder.inside.X with h|⟨x⟩
  · exact .inr ⟨h, inferInstance⟩
  exact .inl ⟨(P.surj x.some).choose⟩

abbrev underlyingPlacement : MonochromeFan b.cylinderSite c.cylinderSite :=
  RegularOp.weightZero (fun _ => ⟨b.act⟩) ⟨c.act⟩ P.op P.big

abbrev toFan : UnaryFan b.cylinderSite c.cylinderSite := P.underlyingPlacement.toAdmissibleOp

abbrev localDiagram (X : Labels) : Context X True b.cylinderSite c.cylinderSite :=
  weightZeroContext X P.op P.big ⟨b.act⟩ ⟨c.act⟩

lemma singleColor (w : Profile Z.cylinder) : CapturesExterior w P.e P.toFan :=
  ⟨funext fun | () => rfl, fun _ x hx =>
    (hx (mem_iUnion.mpr ⟨(), P.surj x⟩)).elim⟩

abbrev transportGraph (g : FramedInsertion.Graph Y.toOpenManifold) := g.chart P.base P.band

lemma height (y) : (P.transportGraph g).height (P.base y) = g.height y :=
  g.chart_height P.base P.band y

lemma criticalLevel (y) :
    P.base y ∈ Graph.criticalLevel (P.transportGraph g) t ↔ y ∈ Graph.criticalLevel g t := by
  rw [Graph.criticalLevel, mem_ofPred_eq, P.height, g.chart_slope_zero]
  rfl

lemma markedSurface :
    pullFrame (Inner Y.cylinder) P.e.f (WeightedTangle.frame c.act) =
      WeightedTangle.frame b.act := by
  rw [← P.sends]
  exact congrArg Field.frame (P.op.pull_insert (fun _ => b.act) ())

lemma markedSite (y) : P.base y ∈ c.markedSites ↔ y ∈ b.markedSites := by
  let z : Band := ⟨0, by constructor <;> norm_num⟩
  have k := (place_here P.e (y, z)).same (congrFun P.markedSurface _)
  rw [b.footprints, c.footprints, P.prod_eq] at k
  exact k.symm

lemma regularTime (h : RegularTime g t) : RegularTime (P.transportGraph g) t := by
  rintro ⟨z, hz⟩
  obtain ⟨y, rfl⟩ := (show Surjective P.base from P.base.surjective) z
  exact h ⟨y, (P.criticalLevel y).mp hz⟩

lemma regularSlice (h : RegularSlice b g t) : RegularSlice c (P.transportGraph g) t := by
  refine ⟨P.regularTime h.regularTime, ?_⟩
  intro z hz
  obtain ⟨y, rfl⟩ := (show Surjective P.base from P.base.surjective) z
  rw [P.height]
  exact h.miss y ((P.markedSite y).mp hz)

lemma regularEnds (i : RegularEnds b g l r) : RegularEnds c (P.transportGraph g) l r :=
  ⟨i.lt, P.regularSlice i.low, P.regularSlice i.high⟩

lemma regularThroughout (h : RegularThroughout g l r) :
    RegularThroughout (P.transportGraph g) l r :=
  fun _ m => P.regularTime (h _ m)

lemma admissibleGraph (h : AdmissibleGraph b g) : AdmissibleGraph c (P.transportGraph g) where
  finite t := by
    apply ((h.finite t).image P.base).subset
    intro z hz
    obtain ⟨y, rfl⟩ := (show Surjective P.base from P.base.surjective) z
    exact ⟨y, (P.criticalLevel y).mp hz, rfl⟩
  unmarked z hz := by
    obtain ⟨y, rfl⟩ := (show Surjective P.base from P.base.surjective) z
    exact fun e => (h.unmarked y ((P.markedSite y).mp hz))
      ((g.chart_slope_zero _ _ y).mp e)

lemma movieInterval (h : MovieInterval g l r) : MovieInterval (P.transportGraph g) l r where
  lt := h.lt
  low z := by
    obtain ⟨y, rfl⟩ := (show Surjective P.base from P.base.surjective) z
    rw [P.height]
    exact h.low y
  high z := by
    obtain ⟨y, rfl⟩ := (show Surjective P.base from P.base.surjective) z
    rw [P.height]
    exact h.high y

lemma frame (g : FramedInsertion.Graph Y.toOpenManifold) :
    pullFrame (Spacetime Y.toOpenManifold) (B := Spacetime Z.toOpenManifold) (Prod.map P.e.f id)
      (P.transportGraph g).frame = g.frame := by
  rw [P.prod_eq]
  exact g.chart_frame ..

lemma slice (g : FramedInsertion.Graph Y.toOpenManifold) (t) :
    pullFrame (Inner Y.cylinder) P.e.f ((P.transportGraph g).slice t) = g.slice t := by
  funext x
  unfold Graph.slice
  rw [← P.frame g]
  refine ((place_here P.e x).smoothAt.pullFrame_comp
    (smoothAt_id.pair (smoothAt_const (B := openUnitInterval) t)) _).trans ?_
  symm
  exact ((smoothAt_id.pair (smoothAt_const (B := openUnitInterval) t)).pullFrame_comp
    (C := Spacetime Z.toOpenManifold) (g := Prod.map P.e.f id)
    (((place_here P.e x).smoothAt.comp smoothAt_fst).pair smoothAt_snd) _)

lemma weightedFrame (g : FramedInsertion.Graph Y.toOpenManifold) (t j) :
    pullFrame (Inner Y.cylinder) (B := Inner Z.cylinder)
      P.e.f (c.frameWithBackground (P.transportGraph g) t j) = b.frameWithBackground g t j := by
  unfold MarkedSurface.frameWithBackground
  rcases eq_or_ne j 1 with rfl|h
  · rw [c.stack_1, b.stack_1, P.slice]
  rcases eq_or_ne j 0 with rfl|n
  · rw [c.stack_zero, b.stack_zero, P.markedSurface]
  rw [c.stack_off _ h n, b.stack_off _ h n]
  rfl

abbrev slot : SlotOp (b.cylinderSite.fiber 1) (c.cylinderSite.fiber 1) :=
  P.toFan.fiber 1

lemma slot_e : frameMap P.slot = P.e.f :=
  congrArg Manifold.Collars.OrientedEmbedding.f (congrFun (P.toFan.placements_eq 1) ())

lemma deploy (g : FramedInsertion.Graph Y.toOpenManifold) (K : BallOperations) :
    PlacedAlong (fun _ => P.slot) (preview K g) (preview K (P.transportGraph g)) := by
  refine ⟨?_, rfl, fun _ _ x h => (h ((P.slot_e.symm.trans rfl) ▸ P.surj x)).elim⟩
  funext z
  refine Fiber.ext ?_ ?_
  · change pullFrame (Spacetime Y.toOpenManifold) (B := Spacetime Z.toOpenManifold)
      (Prod.map (frameMap P.slot) id) (P.transportGraph g).frame z = g.frame z
    rw [P.slot_e, P.frame]
  · change 1 / P.slot.gauges () z.1 = (1 : Circle)
    rw [P.slot.gauges_one]
    exact div_one _

variable {N : Manifold.Collars.CollaredPiece 2} {s : UnitWeightSite N}

abbrev push (v : MountedWindow s b.cylinderSite) : MountedWindow s c.cylinderSite :=
  ⟨⟨P.e.f ∘ v.d.f, v.d.preservesOrientation.comp P.e.preservesOrientation, P.e.inj.comp v.d.inj⟩,
    insertUnaryFan P.toFan v.f⟩

variable {v : OpenUnit → MountedWindow s b.cylinderSite}

lemma scan (g : FramedInsertion.Graph Y.toOpenManifold) (v : OpenUnit → MountedWindow s b.cylinderSite) :
    pullColoredFrame (MountedWindow.d ∘ P.push ∘ v) (c.frameWithBackground (P.transportGraph g)) =
    pullColoredFrame (MountedWindow.d ∘ v) (b.frameWithBackground g) := by
  funext t j x
  unfold pullColoredFrame
  rw [← P.weightedFrame g t j]
  exact ((place_here (v t).d x).smoothAt.pullFrame_comp
    (place_here P.e _).smoothAt _).symm

lemma graphSlab (h : GraphSlab g l r v) : GraphSlab (P.transportGraph g) l r (P.push ∘ v) where
  interior_nonempty := h.interior_nonempty
  unitWeight t m := by
    change SupportedAt 1 (pullColoredFrame _ (c.frameWithBackground (P.transportGraph g)) _)
    rw [P.scan]
    exact h.unitWeight _ m
  stationary t m := by
    refine graft_stationary (P.singleColor _) ?_ (fun _ => rfl)
    rw [show (fun j => pullFrame (Inner Y.cylinder) (B := Inner Z.cylinder)
      P.e.f ((GraphFamily.clock (P.transportGraph g)).weightedFrame c t j)) = b.frameWithBackground g t from funext (P.weightedFrame g t)]
    exact h.stationary _ m
  nest j := by
    change AgreesAtInfinity _ _ (fun t => pullColoredFrame (MountedWindow.d ∘ P.push ∘ v)
        (c.frameWithBackground (P.transportGraph g)) t j)
    rw [P.scan]
    exact h.nest j
  wide j := nest_wide (.const _) (h.wide j)
  plot m := AdmissibleOpPlot.graft wholeSplitter (.const _) (fun _ => h.plot m)

lemma stationarySlab (h : StationarySlab g l r v) :
    StationarySlab (P.transportGraph g) l r (P.push ∘ v) where
  graphExterior := P.graphSlab h.graphSlab
  still := by
    change LocalPlanarPairs _ (c.frameWithBackground (P.transportGraph g)) _ _
    unfold LocalPlanarPairs
    rw [P.scan]
    exact h.still

variable [CompactSpace Y.X] [CompactSpace Z.X]

lemma realizesMovie {K : BallOperations} {x y : s.label} {a : Movie K x y}
    (h : GraphSlab g l r v) (p : RealizesMovie g l r v a) :
    RealizesMovie (P.transportGraph g) l r (P.push ∘ v) a :=
  p.extend (h.wide 1) (g := fun _ => P.slot) (InsertionFamilyOn.const _) (P.deploy g K)

lemma sliceObject (cool : RegularTime g t) :
    P.toFan.regularOp (fun _ => cool.sliceObject b) = (P.regularTime cool).sliceObject c := by
  refine ColoredTangle.by_profile (funext fun j => ?_)
  rw [RegularTime.sliceObject_w]
  funext z
  obtain ⟨x, rfl⟩ := P.surj z
  apply (place_here P.e x).cancel.mp
  have k :=
    (P.singleColor (c.frameWithBackground (P.transportGraph g) t)).read j
      ((cool.sliceObject b).fiber j)
  rw [P.weightedFrame]
  exact congrFun (k.trans (congrFun (cool.sliceObject_w b) j)) _

local notation "I" => Topology.Prism.interval

abbrev operationPath (X : Labels) :
    MovingContext X False (fun _ => b.cylinderSite) (fun _ : I => c.cylinderSite) 0 1 :=
  TermPath.const 0 1 (P.localDiagram X)

lemma slicePath (X : Labels) (i : RegularEnds b g l r) (f : RegularThroughout g l r) :
    (P.operationPath X).fill (f.slicePath X i) = (P.regularThroughout f).slicePath X
      (P.regularEnds i) := by
  refine TermPath.ext (funext fun q => ?_)
  change (looseDiagram X P.toFan).fill (looseTerm X (sliceWire b g _)) =
    looseTerm X (sliceWire c (P.transportGraph g) _)
  have cool := f _ (affineTime_mem i.le q)
  rw [sliceWire_sliceObject b cool, sliceWire_sliceObject c (P.regularTime cool)]
  exact (looseDiagram_fill X P.toFan _).trans (congrArg (looseTerm X) (P.sliceObject cool))

omit [CompactSpace Y.X] [CompactSpace Z.X] in
lemma operationPath_pre (X : Labels) (h : GraphSlab g l r v) (i : RegularEnds b g l r) :
    (P.operationPath X).pre (h.operationPath X i) = (P.graphSlab h).operationPath X
      (P.regularEnds i) :=
  TermPath.ext (funext fun _ => looseDiagram_pre X P.toFan _)

variable {O : OrdinaryTheory} {T : TwistedTheory O} [HasMovieOperations] {K : BallOperations}
    {B : Graph.MovieEvaluation K O} {W : CollisionTransport T}
    {i : RegularEnds b g l r} {u : Arrow T.laurent b.cylinderSite}

abbrev draw (u : Arrow T.laurent b.cylinderSite) : Arrow T.laurent c.cylinderSite :=
  (T.action true).applyContext (P.localDiagram T.labels) u

lemma representsSegment {h : GraphSlab g l r v} (p : RepresentsSegment B W i h u) :
    RepresentsSegment B W (P.regularEnds i) (P.graphSlab h) (P.draw u) := by
  obtain ⟨_, ⟨_, _, _, pf, d⟩, rfl⟩ := p
  refine ⟨_, ⟨_, _, _, P.realizesMovie h pf, d⟩, ?_⟩
  rw [← P.operationPath_pre _ h, W.carry_pre]
  exact W.carry_const ..

lemma segmentValue (p : SegmentValue B W i u) :
    SegmentValue B W (P.regularEnds i) (P.draw u) := by
  induction p with
  | regularThroughout i f =>
    rw [draw, ← W.carry_const _ (0 : I) 1 (P.localDiagram _), W.carry_transportId, P.slicePath]
    exact .regularThroughout ..
  | stationary k p => exact .stationary (P.stationarySlab k) (P.representsSegment p)
  | join p q x y =>
    rw [draw, (T.action true).applyContext_mul _ _ _ (q.route.join p.route)]
    exact .join x y

theorem total (B : Graph.MovieEvaluation K O) (W : CollisionTransport T)
    (h : AdmissibleGraph b g) :
    P.draw (h.total B W) = (P.admissibleGraph h).total B W := by
  obtain ⟨_, _, j⟩ := snap_movieInterval g
  rw [h.total_eq B W j, (P.admissibleGraph h).total_eq B W (P.movieInterval j)]
  exact (P.segmentValue (h.segmentValue B W (j.regularEnds b))).unique (P.admissibleGraph h)
    ((P.admissibleGraph h).segmentValue B W _)

end GraphPlacement

/-! ## Deformation to a graph with similar framing -/

lemma marked_eq (g : FramedInsertion.Graph Y.toOpenManifold) (t : OpenUnit) :
    g.levelCriticalPoints t = criticalLevel g t :=
  Set.ext fun _ => and_congr eq_comm Iff.rfl

lemma admissibleGraph_iff :
    AdmissibleGraph b g ↔ g.GenericCriticalPoints b.markedSites := by
  unfold Graph.GenericCriticalPoints
  simp_rw [marked_eq]
  exact ⟨fun s t => ⟨s.finite t, disjoint_left.mpr fun _ m => s.misses m⟩,
    fun f => ⟨fun t => (f t).1,
      fun y m e => disjoint_left.mp (f (g.height y)).2 ⟨rfl, e⟩ m⟩⟩

theorem AdmissibleGraph.together [CompactSpace Y.X]
    {O : OrdinaryTheory} {T : TwistedTheory O} [HasMovieOperations] {K : BallOperations}
    (B : Graph.MovieEvaluation K O) (W : CollisionTransport T)
    {h : FramedInsertion.Graph Y.toOpenManifold} (s : AdmissibleGraph b g) (d : AdmissibleGraph b h)
    (tick : 0 < g.timeWeight * h.timeWeight) (mark : 0 < g.depthWeight * h.depthWeight) :
    s.total B W = d.total B W := by
  obtain ⟨G, m, f, rfl, rfl⟩ := (admissibleGraph_iff.mp s).path (admissibleGraph_iff.mp d)
    b.fin.countable tick mark
  exact GraphHomotopy.valuesAgree B W ⟨G, m⟩ isPreconnected_univ
    (fun x _ => admissibleGraph_iff.mpr (f x))
    (show (0 : ℝ) ∈ _ from trivial) (show (1 : ℝ) ∈ _ from trivial) s d

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
