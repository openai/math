import OAI.Geometry.ExoticSphere.Sweep.IntegralLift

/-!
Evaluate regular and stationary intervals of a graph movie and compare opposite sides of the
resulting transport square.
-/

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

local notation "I" => Topology.Prism.interval

structure RegularEnds {Y : Manifold.Collars.OrientedManifold 2} (b : MarkedSurface Y)
    (g : FramedInsertion.Graph Y.toOpenManifold) (l r : OpenUnit) :
    Prop where
  lt : l < r
  low : RegularSlice b g l
  high : RegularSlice b g r

variable {Y : Manifold.Collars.OrientedManifold 2} {b : MarkedSurface Y}
  {g : FramedInsertion.Graph Y.toOpenManifold}
    {l m r : OpenUnit}
    {M : Manifold.Collars.CollaredPiece 2} {s : UnitWeightSite M}

lemma RegularEnds.le (i : RegularEnds b g l r) : l ≤ r := i.lt.le

lemma RegularEnds.merge (i : RegularEnds b g l m) (j : RegularEnds b g m r) :
    RegularEnds b g l r :=
  ⟨i.lt.trans j.lt, i.low, j.high⟩

def RegularThroughout (g : FramedInsertion.Graph Y.toOpenManifold) (l r : OpenUnit) :=
  ∀ t ∈ Icc l r, RegularTime g t

lemma RegularThroughout.sub {l' r' : OpenUnit} (h : RegularThroughout g l r)
    (i : Icc l' r' ⊆ Icc l r) :
    RegularThroughout g l' r' :=
  fun _ h' => h _ (i h')

variable [CompactSpace Y.X] {P : Topology.Prism}

open scoped Classical in

def sliceWire (b : MarkedSurface Y) (g : FramedInsertion.Graph Y.toOpenManifold) (t : OpenUnit) :
    ColoredTangle b.cylinderSite :=
  if h : RegularTime g t then h.sliceObject b else b.wire.toColoredTangle

lemma sliceWire_sliceObject (b : MarkedSurface Y) {t : OpenUnit} (h : RegularTime g t) :
    sliceWire b g t = h.sliceObject b :=
  dite_eq_left h

abbrev sliceTerm (X : Labels) (b : MarkedSurface Y) (g : FramedInsertion.Graph Y.toOpenManifold)
    (t : OpenUnit) :
    ClosedTerm X False b.cylinderSite :=
  ClosedTerm.ofColoredTangle X (sliceWire b g t) False.elim

lemma sliceTerm_smoothFamily {k : ℕ} {A : OpenManifold k} {V : Set A.X}
    {D : GraphFamily A Y.toOpenManifold}
    (X : Labels) (b : MarkedSurface Y)
    (cs : IsCompact V) (cool : ∀ p ∈ V, RegularTime (D.g p) (D.time p))
    {f} (h : SmoothChangeOn (vec P.E) A P.s V f) :
    TermPlot (fun q : P => sliceTerm X b (D.g (f q.val)) (D.time (f q.val))) := by
  refine TermPlot.ofColoredTangle X (.const _) (sliceObject_smoothFamily b cs cool h _ ?_) _
  intro q
  rw [sliceWire_sliceObject b (cool _ (h.maps q.prop)), RegularTime.sliceObject_w]

namespace RegularSlice
variable (h : RegularSlice b g l)

abbrev sliceTerm (X : Labels) : ClosedTerm X True b.cylinderSite :=
  ClosedTerm.of X h.sliceObject

lemma sliceTerm_eq (X : Labels) :
    Graph.sliceTerm X b g l = (h.sliceTerm X).allowCollisions :=
  congrArg (fun a => ClosedTerm.ofColoredTangle X (g := False) a False.elim)
    (sliceWire_sliceObject b h.regularTime)

include h in
lemma sliceTerm_disjointColors (X : Labels) :
    DisjointWeights (Graph.sliceTerm X b g l).profile := by
  rw [h.sliceTerm_eq]
  exact (h.sliceTerm X).disjointWeights

lemma sliceTerm_target {X : Labels} {x : ClosedTerm X True b.cylinderSite}
    (e : x.allowCollisions = Graph.sliceTerm X b g l) : x = h.sliceTerm X := by
  rw [h.sliceTerm_eq] at e
  have w := congrArg Term.profile e
  have m := congrArg Term.marks e
  exact ClosedTerm.ext w m

end RegularSlice

abbrev midpointed : Inhabited OpenUnit := ⟨midTime⟩
attribute [local instance] midpointed

namespace RegularThroughout

variable (X : Labels) (h : RegularThroughout g l r) (i : RegularEnds b g l r)

include h in
lemma plot {f} (hf : SmoothChangeOn (vec P.E) openUnitInterval P.s (Icc l r) f) :
    TermPlot (fun q : P => sliceTerm X b g (f q.val)) :=
  sliceTerm_smoothFamily (D := GraphFamily.clock g) X b (show IsCompact
      (Icc l r) from isCompact_Icc) h hf

def slicePath : ClosedPath X False (fun _ : I => b.cylinderSite) 0 1 :=
  ⟨fun q => sliceTerm X b g (affineTime l r q),
    plot X h (b := b) (affineTime_change i.le),
    by rw [affineTime_zero]; exact i.low.sliceTerm_disjointColors X,
    by rw [affineTime_one]; exact i.high.sliceTerm_disjointColors X⟩

lemma slicePath_lo : (slicePath X h i).lo = i.low.sliceTerm X :=
  i.low.sliceTerm_target (show sliceTerm X b g (affineTime l r 0) = _ from by rw [affineTime_zero])

lemma slicePath_hi : (slicePath X h i).hi = i.high.sliceTerm X :=
  i.high.sliceTerm_target (show sliceTerm X b g (affineTime l r 1) = _ from by rw [affineTime_one])

end RegularThroughout

section

variable {M N TmRoom : Manifold.Collars.CollaredPiece 2} {c : WeightedTangle.Site M}
  {a : WeightedTangle.Site N} {d : WeightedTangle.Site TmRoom}

abbrev looseTerm (X : Labels) (x : ColoredTangle c) :=
  ClosedTerm.ofColoredTangle X (g := False) x False.elim

abbrev looseDiagram (X : Labels) (F : UnaryFan a c) : Context X False a c :=
  Term.ofAdmissibleOp X F False.elim

lemma looseDiagram_fill (X : Labels) (F : UnaryFan a c) (x : ColoredTangle a) :
    (looseDiagram X F).fill (looseTerm X x) = looseTerm X (F.regularOp (fun _ => x)) :=
  Term.plug_ofColoredTangle F False.elim (fun _ => x) (fun _ => False.elim)

lemma looseDiagram_pre (X : Labels) (F : UnaryFan a c) (G : UnaryFan d a) :
    (looseDiagram X F).pre (looseDiagram X G) =
      looseDiagram X (insertUnaryFan F G) := by
  let x := d.exists_regularTangle.some.toColoredTangle
  refine Context.test (looseTerm X x) (looseTerm X x) ?_ ?_
  · rw [Context.pre_e]
    exact panel_ext (funext (F.nested (fun _ => d) wholeSplitter
      (fun _ => G.toColoredOp) () ())).symm
  · rw [Context.fill_pre, looseDiagram_fill, looseDiagram_fill, looseDiagram_fill]
    rfl

end

abbrev exteriorTerm (X : Labels) (v : MountedWindow s b.cylinderSite) :=
  looseDiagram X v.f

section

variable {k : ℕ} {A : OpenManifold k} {V : Set A.X}
    {D : GraphFamily A Y.toOpenManifold} {v : A.X → MountedWindow s b.cylinderSite}

omit [CompactSpace Y.X] in
lemma GraphExterior.exteriorTerm_plot (h : GraphExterior D V v) (X : Labels)
    {f} (hf : SmoothChangeOn (vec P.E) A P.s V f) :
    TermPlot (fun q : P => exteriorTerm X (v (f q.val))) :=
  TermPlot.ofAdmissibleOp X (h.plot hf) _

lemma GraphExterior.fill_exteriorTerm (h : GraphExterior D V v) {p : A.X} (hp : p ∈ V) (X : Labels)
    {x} (cue : RealizesSlice (D.g p) (D.time p) (v p) x)
    (c : RegularTime (D.g p) (D.time p)) :
    (exteriorTerm X (v p)).fill (s.ofWire X x) = sliceTerm X b (D.g p) (D.time p) :=
  (looseDiagram_fill X (v p).f (s.withWeightOne x).toColoredTangle).trans (congrArg (looseTerm X)
    ((h.sliceObject hp cue c).trans (sliceWire_sliceObject b c).symm))

end

variable {v : OpenUnit → MountedWindow s b.cylinderSite}

def GraphSlab.operationPath (X : Labels) (h : GraphSlab g l r v) (i : RegularEnds b g l r) :
    MovingContext X False (fun _ => s.site) (fun _ : I => b.cylinderSite) 0 1 :=
  ⟨fun q => exteriorTerm X (v (affineTime l r q)),
    h.exteriorTerm_plot X (affineTime_change i.le),
    by rw [affineTime_zero]; exact h.disjointColors ⟨le_rfl,i.le⟩ i.low,
    by rw [affineTime_one]; exact h.disjointColors ⟨i.le,le_rfl⟩ i.high⟩

lemma GraphSlab.operationPath_start (X : Labels) (h : GraphSlab g l r v) (i : RegularEnds b g l r)
    {x} (cue : RealizesSlice g l (v l) x) :
    Context.fill (h.operationPath X i).lo (s.ofWire X x) = i.low.sliceTerm X := by
  apply i.low.sliceTerm_target
  change (exteriorTerm X (v (affineTime l r 0))).fill (s.ofWire X x) = _
  rw [affineTime_zero]
  exact h.fill_exteriorTerm ⟨le_rfl, i.le⟩ X cue i.low.regularTime

lemma GraphSlab.operationPath_finish (X : Labels) (h : GraphSlab g l r v) (i : RegularEnds b g l r)
    {x} (cue : RealizesSlice g r (v r) x) :
    Context.fill (h.operationPath X i).hi (s.ofWire X x) = i.high.sliceTerm X := by
  apply i.high.sliceTerm_target
  change (exteriorTerm X (v (affineTime l r 1))).fill (s.ofWire X x) = _
  rw [affineTime_one]
  exact h.fill_exteriorTerm ⟨i.le, le_rfl⟩ X cue i.high.regularTime

omit [CompactSpace Y.X] in
lemma GraphSlab.operationPath_pre {N : Manifold.Collars.CollaredPiece 2} {t : UnitWeightSite N}
    {w : OpenUnit → MountedWindow t b.cylinderSite}
    {k : OpenUnit → MountedWindow s t.site}
    (X : Labels) (h : GraphSlab g l r w) (e : GraphSlab g l r v)
    (d : InnerFamily openUnitInterval (Icc l r) k) (u : NestedFamilies (Icc l r) w k v)
      (i : RegularEnds b g l r) :
    (h.operationPath X i).pre ((d.localizeScale i.le).operationPath X).loosen =
      e.operationPath X i :=
  TermPath.ext (funext fun q =>
    (looseDiagram_pre X (w _).f (k _).f).trans
      (congrArg (looseDiagram X) (u _ (affineTime_mem i.le q))))

abbrev triangularParameter (l m r : OpenUnit) (z : ℝ × ℝ) :=
  clipTime l (clipTime m r z.2) z.1

lemma affineTimeFirst :
    SmoothChangeOn (vec (ℝ × ℝ)) R unitSquareSet unitIntervalSet Prod.fst :=
  ⟨fun _ h => h.1, fun _ _ => (smoothAt_of_global contDiff_fst.contMDiff _).smoothGermWithin⟩

lemma affineTimeSecond :
    SmoothChangeOn (vec (ℝ × ℝ)) R unitSquareSet unitIntervalSet Prod.snd :=
  ⟨fun _ h => h.2, fun _ _ => (smoothAt_of_global contDiff_snd.contMDiff _).smoothGermWithin⟩

lemma triangularParameter_change (a : l ≤ m) (k : m ≤ r) :
    SmoothChangeOn (vec (ℝ × ℝ)) openUnitInterval unitSquareSet (Icc l r)
      (triangularParameter l m r) := by
  have f := (clipTime_change k).comp affineTimeSecond
  constructor
  · intro z hz
    have v := f.maps hz
    have e := (clipTime_change (a.trans v.1)).maps (affineTimeFirst.maps hz)
    exact ⟨e.1, e.2.trans v.2⟩
  intro z hz
  exact twoSpeedTime_smoothOn hz (smoothAt_const (B := openUnitInterval) l).smoothGermWithin
    (smoothAt_const (B := openUnitInterval) l).smoothGermWithin
    (f.smooth z hz) le_rfl (a.trans (f.maps hz).1)
    (smoothAt_const (B := R) (0 : ℝ)).smoothGermWithin (affineTimeFirst.smooth z hz)

abbrev triangularParameterQ (l m r : OpenUnit) (z : Topology.Prism.prod I I) :=
  triangularParameter l m r z.val

lemma triangularParameter_low (l m r : OpenUnit) (q : I) :
    triangularParameterQ l m r (Topology.Prism.pair q 0) = affineTime l m q :=
  congrArg (fun t => affineTime l t q) (affineTime_zero m r)

lemma triangularParameter_high (l m r : OpenUnit) (q : I) :
    triangularParameterQ l m r (Topology.Prism.pair q 1) = affineTime l r q :=
  congrArg (fun t => affineTime l t q) (affineTime_one m r)

lemma triangularParameter_left (l m r : OpenUnit) (q : I) :
    triangularParameterQ l m r (Topology.Prism.pair 0 q) = l :=
  affineTime_zero l (affineTime m r q)

lemma triangularParameter_right (l m r : OpenUnit) (q : I) :
    triangularParameterQ l m r (Topology.Prism.pair 1 q) = affineTime m r q :=
  affineTime_one l (affineTime m r q)

variable {O : OrdinaryTheory} {T : TwistedTheory O}

lemma RegularThroughout.run_split (W : CollisionTransport T)
    (i : RegularEnds b g l m) (j : RegularEnds b g m r)
    (h : RegularThroughout g l r) (s₁ : RegularThroughout g l m) (s₂ : RegularThroughout g m r) :
    W.transportId (h.slicePath T.labels (i.merge j)) =
      W.transportId (s₂.slicePath T.labels j) * W.transportId (s₁.slicePath T.labels i) := by
  have pp : TermPlot (fun z => sliceTerm T.labels b g (triangularParameterQ l m r z)) :=
    h.plot T.labels (P := Topology.Prism.prod I I) (triangularParameter_change i.le j.le)
  have e := (W.parallel_square
    (s₁.slicePath T.labels i)
    (h.slicePath T.labels (i.merge j))
    (TermPath.const 0 1 (i.low.sliceTerm T.labels))
    (s₂.slicePath T.labels j) pp
    (fun q => by rw [triangularParameter_low]; rfl)
    (fun q => by rw [triangularParameter_high]; rfl)
    (fun q => by rw [triangularParameter_left, i.low.sliceTerm_eq]; rfl)
    (fun q => by rw [triangularParameter_right]; rfl)).balance
  rw [← e, Transport.transportId_const,
    ← h.slicePath_lo T.labels (i.merge j)]
  exact (Interpretation.mul_idArrow _).symm

omit [CompactSpace Y.X] in
lemma GraphSlab.carry_split (W : CollisionTransport T)
    (i : RegularEnds b g l m) (j : RegularEnds b g m r)
    (h : GraphSlab g l r v) (s₁ : GraphSlab g l m v) (s₂ : GraphSlab g m r v)
    (u w : Arrow T.laurent s.site) (e : w.src = u.tgt) :
    W.carry (h.operationPath T.labels (i.merge j)) (w * u) =
      W.carry (s₂.operationPath T.labels j) w * W.carry (s₁.operationPath T.labels i) u := by
  have pp : TermPlot (fun z => exteriorTerm T.labels (v (triangularParameterQ l m r z))) :=
    h.exteriorTerm_plot T.labels (P := Topology.Prism.prod I I) (triangularParameter_change i.le j.le)
  let f := h.operationPath T.labels (i.merge j)
  have left (q : I) :
      exteriorTerm T.labels (v (triangularParameterQ l m r (Topology.Prism.pair 0 q))) =
      (TermPath.const (g := False) 0 1 f.lo).atP q :=
    congrArg (exteriorTerm T.labels ∘ v) ((triangularParameter_left _ _ _ q).trans (affineTime_zero l r).symm)
  have eq := W.carry_square
    (s₁.operationPath T.labels i)
    f
    (TermPath.const 0 1 f.lo)
    (s₂.operationPath T.labels j)
    pp
    (fun q => by rw [triangularParameter_low]; rfl)
    (fun q => by rw [triangularParameter_high]; rfl)
    left
    (fun q => by rw [triangularParameter_right]; rfl)
    u (w*u) (T.laurent.idArrow u.src) w e rfl (Interpretation.mul_idArrow _).symm
  rw [eq, Transport.carry_const, FunctorialAction.applyContext_idArrow]
  exact (Interpretation.mul_idArrow _).symm

variable [HasMovieOperations] {K : BallOperations}
    (B : Graph.MovieEvaluation K O) (W : CollisionTransport T)

def RepresentsSegment (i : RegularEnds b g l r) (h : GraphSlab g l r v)
    (u : Arrow T.laurent b.cylinderSite) :=
  ∃ w : Arrow T.integral s.site, MountedLift B T g l r v w ∧
    W.carry (h.operationPath T.labels i) (T.localizedArrow w) = u

namespace RepresentsSegment

lemma stationarySlab (i : RegularEnds b g l r) (c : StationarySlab g l r v) :
    ∃ u, RepresentsSegment B W i c.graphSlab u :=
  let ⟨_, p⟩ := MountedLift.exists B T c i.le i.low.regularTime i.high.regularTime
  ⟨_, _, p, rfl⟩

lemma regularThroughout (i : RegularEnds b g l r) (h : GraphSlab g l r v)
    (f : RegularThroughout g l r) :
    RepresentsSegment B W i h (W.transportId (f.slicePath T.labels i)) := by
  obtain ⟨x, y, a, p⟩ := h.realizesMovie K i.le i.low.regularTime i.high.regularTime
  obtain ⟨j, sit, tr, cue⟩ := p.exists_tracingPath h f
  obtain rfl : a = j.traceMovie K sit := eq_run _ _ _ tr
  refine ⟨_, ⟨_, _, _, p, IntegralLift.of_traceMovie B T j sit⟩, ?_⟩
  rw [← W.transportId_localizedArrow, W.toTransport.carry_transportId]
  apply congrArg W.toTransport.transportId
  exact TermPath.ext (funext fun q => h.fill_exteriorTerm (affineTime_mem i.le q) T.labels
    (cue q.val) (f _ (affineTime_mem i.le q)))

variable {B W} {u w : Arrow T.laurent b.cylinderSite}

lemma mul {i : RegularEnds b g l m} {j : RegularEnds b g m r}
    {s₁ : GraphSlab g l m v} {s₂ : GraphSlab g m r v}
    (p : RepresentsSegment B W i s₁ u) (q : RepresentsSegment B W j s₂ w)
    (h : GraphSlab g l r v) : RepresentsSegment B W (i.merge j) h (w * u) := by
  obtain ⟨_, pu, rfl⟩ := p
  obtain ⟨_, pw, rfl⟩ := q
  refine ⟨_, pu.mul pw h, ?_⟩
  rw [T.localizedArrow_mul (pu.join pw)]
  exact h.carry_split W i j s₁ s₂ _ _ (pu.join pw)

variable {i : RegularEnds b g l r} {h : GraphSlab g l r v}

lemma unique (p : RepresentsSegment B W i h u) (q : RepresentsSegment B W i h w)
    (c : StationarySlab g l r v) : u = w := by
  obtain ⟨_, pu, rfl⟩ := p
  obtain ⟨_, pw, rfl⟩ := q
  rw [pu.unique pw c]

lemma widen {N : Manifold.Collars.CollaredPiece 2} {t : UnitWeightSite N}
    {v' : OpenUnit → MountedWindow t b.cylinderSite}
    {k : OpenUnit → MountedWindow s t.site}
    (p : RepresentsSegment B W i h u) (h' : GraphSlab g l r v')
    (d : InnerFamily openUnitInterval (Icc l r) k)
    (lined : NestedFamilies (Icc l r) v' k v) :
    RepresentsSegment B W i h' u := by
  obtain ⟨_, pu, rfl⟩ := p
  refine ⟨_, pu.widen h' d lined, ?_⟩
  rw [← W.carry_localizedArrow, ← Transport.carry_pre, h'.operationPath_pre T.labels h d lined i]

lemma route (p : RepresentsSegment B W i h u) :
    u.Route (i.low.sliceTerm T.labels) (i.high.sliceTerm T.labels) := by
  obtain ⟨_, ⟨_, _, _, pa, ca⟩, rfl⟩ := p
  rw [← h.operationPath_start _ i pa.left, ← h.operationPath_finish _ i pa.right]
  exact (T.localizedArrow_route ca.route).carry ..

end RepresentsSegment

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
local notation "I" => Topology.Prism.interval

variable {Y : Manifold.Collars.OrientedManifold 2} [CompactSpace Y.X] {b : MarkedSurface Y}
    {w : GraphHomotopy R Y} {l m r t : OpenUnit}
    {M : Manifold.Collars.CollaredPiece 2} {s : UnitWeightSite M}

def CommonRegularSlice (b : MarkedSurface Y) (w : GraphHomotopy R Y) (t : OpenUnit) :=
  ∀ p ∈ unitIntervalSet, RegularSlice b (w.g p) t

structure CommonRegularEnds (b : MarkedSurface Y) (w : GraphHomotopy R Y) (l r : OpenUnit) :
    Prop where
  lt : l < r
  low : CommonRegularSlice b w l
  high : CommonRegularSlice b w r

section

omit [CompactSpace Y.X]
lemma CommonRegularEnds.le (i : CommonRegularEnds b w l r) : l ≤ r := i.lt.le

lemma CommonRegularEnds.regularEnds (i : CommonRegularEnds b w l r) {p} (hp : p ∈ unitIntervalSet) :
    RegularEnds b (w.g p) l r :=
  ⟨i.lt, i.low _ hp, i.high _ hp⟩

lemma slice_reparam (t : OpenUnit) (ht : t ∈ Icc l r) :
    SmoothChangeOn (vec ℝ) (R.prod openUnitInterval)
      unitIntervalSet (unitIntervalSet ×ˢ Icc l r) (fun p => (p, t)) :=
  ⟨fun _ hp => ⟨hp, ht⟩,
    fun p hp => (intervalChange.smooth p hp).pair (smoothAt_const (B := openUnitInterval) t).smoothGermWithin⟩

lemma square_reparam (le : l ≤ r) :
    SmoothChangeOn (vec (ℝ × ℝ)) (R.prod openUnitInterval)
      unitSquareSet (unitIntervalSet ×ˢ Icc l r) (fun z => (z.1, clipTime l r z.2)) :=
  let h := (clipTime_change le).comp affineTimeSecond
  ⟨fun _ hz => ⟨hz.1, h.maps hz⟩, fun z hz =>
    (affineTimeFirst.smooth z hz).pair (h.smooth z hz)⟩

lemma markedCompact : IsCompact (unitIntervalSet ×ˢ Icc l r) :=
  isCompact_Icc.prod isCompact_Icc

end

def CommonRegularSlice.step (X : Labels) (p : CommonRegularSlice b w t) :
    ClosedPath X False (fun _ : I => b.cylinderSite) 0 1 :=
  ⟨fun q => sliceTerm X b (w.g q.val) t,
    sliceTerm_smoothFamily (D := w.graphFamily) (P := I) (f := fun q => (q, t)) X b
      (markedCompact (l := t) (r := t))
      (fun z hz => (show RegularTime (w.g z.1) z.2 from le_antisymm hz.2.1 hz.2.2 ▸
            (p _ hz.1).regularTime))
      (slice_reparam t (l := t) (r := t) ⟨le_rfl, le_rfl⟩),
    (p _ zero01).sliceTerm_disjointColors X, (p _ one01).sliceTerm_disjointColors X⟩

variable {O : OrdinaryTheory} {T : TwistedTheory O}

/-- Commuting square of slab arrows. -/
def TransportSquare (W : CollisionTransport T) (p : CommonRegularSlice b w l)
    (q : CommonRegularSlice b w r)
    (u v : Arrow T.laurent b.cylinderSite) :=
  W.transportId (q.step T.labels) * u = v * W.transportId (p.step T.labels)

namespace TransportSquare

lemma mul {W : CollisionTransport T} {p : CommonRegularSlice b w l} {q : CommonRegularSlice b w m}
    {z : CommonRegularSlice b w r}
    {u v u' v'} (a : TransportSquare W p q u v) (c : TransportSquare W q z u' v') :
    TransportSquare W p z (u' * u) (v' * v) := by
  unfold TransportSquare at *
  rw [← mul_assoc, c, mul_assoc, a, ← mul_assoc]

lemma regularThroughout (W : CollisionTransport T)
    (i : CommonRegularEnds b w l r) (f : ∀ p ∈ unitIntervalSet, RegularThroughout (w.g p) l r) :
    TransportSquare W i.low i.high
      (W.transportId ((f _ zero01).slicePath T.labels (i.regularEnds zero01)))
      (W.transportId ((f _ one01).slicePath T.labels (i.regularEnds one01))) := by
  have pp : TermPlot (fun z : Topology.Prism.prod I I =>
      sliceTerm T.labels b (w.g (Topology.Prism.left z).val) (affineTime l r (Topology.Prism.right z))) :=
    sliceTerm_smoothFamily (D := w.graphFamily) (P := Topology.Prism.prod I I) T.labels b markedCompact
      (fun _ hz => f _ hz.1 _ hz.2) (square_reparam i.le)
  exact (W.parallel_square (i.low.step T.labels) (i.high.step T.labels)
    ((f _ zero01).slicePath T.labels (i.regularEnds zero01))
    ((f _ one01).slicePath T.labels (i.regularEnds one01))
    pp
    (fun p => congrArg (sliceTerm T.labels b (w.g p.val)) (affineTime_zero l r))
    (fun p => congrArg (sliceTerm T.labels b (w.g p.val)) (affineTime_one l r))
    (fun _ => rfl) (fun _ => rfl)).balance

end TransportSquare

variable {v : ℝ × OpenUnit → MountedWindow s b.cylinderSite}

namespace StationaryHomotopy

def operationAlongHomotopy (D : StationaryHomotopy w unitIntervalSet l r v)
    (p : CommonRegularSlice b w t) (ht : t ∈ Icc l r) (X : Labels) :
    MovingContext X False (fun _ => s.site) (fun _ : I => b.cylinderSite) 0 1 :=
  ⟨fun q => exteriorTerm X (v (q.val, t)),
    D.graphExterior.exteriorTerm_plot (P := I) (f := fun q => (q, t)) X (slice_reparam t ht),
    D.graphExterior.disjointColors ⟨zero01, ht⟩ (p _ zero01), D.graphExterior.disjointColors ⟨one01, ht⟩ (p _ one01)⟩

omit [CompactSpace Y.X] in
lemma carries (D : StationaryHomotopy w unitIntervalSet l r v)
    (W : CollisionTransport T) (i : CommonRegularEnds b w l r) (u u' a c : Arrow T.laurent s.site)
    (e : c.src = u.tgt) (e' : u'.src = a.tgt) (h : c * u = u' * a) :
    W.carry (D.operationAlongHomotopy i.high ⟨i.le, le_rfl⟩ T.labels) c *
      W.carry ((D.row zero01).graphSlab.operationPath T.labels (i.regularEnds zero01)) u =
    W.carry ((D.row one01).graphSlab.operationPath T.labels (i.regularEnds one01)) u' *
      W.carry (D.operationAlongHomotopy i.low ⟨le_rfl, i.le⟩ T.labels) a := by
  have pp : TermPlot (fun z : Topology.Prism.prod I I =>
      exteriorTerm T.labels (v ((Topology.Prism.left z).val, affineTime l r (Topology.Prism.right z)))) :=
    D.graphExterior.exteriorTerm_plot (P := Topology.Prism.prod I I) T.labels (square_reparam i.le)
  symm
  exact W.carry_square (D.operationAlongHomotopy i.low ⟨le_rfl, i.le⟩ T.labels)
    (D.operationAlongHomotopy i.high ⟨i.le, le_rfl⟩ T.labels)
    ((D.row zero01).graphSlab.operationPath T.labels (i.regularEnds zero01))
    ((D.row one01).graphSlab.operationPath T.labels (i.regularEnds one01))
    pp
    (fun p => congrArg (fun t => exteriorTerm T.labels (v (p.val, t))) (affineTime_zero l r))
    (fun p => congrArg (fun t => exteriorTerm T.labels (v (p.val, t))) (affineTime_one l r))
    (fun _ => rfl) (fun _ => rfl)
    a c u u' e' e h.symm

lemma carry_sliceTransport (D : StationaryHomotopy w unitIntervalSet l r v) (W : CollisionTransport T)
    (p : CommonRegularSlice b w t) (ht : t ∈ Icc l r)
    {x y : s.label} (j : ObjectPath x y)
    (c : ∀ q ∈ unitIntervalSet, RealizesSlice (w.g q) t (v (q, t)) (j.curve q)) :
    W.carry (D.operationAlongHomotopy p ht T.labels)
      (T.localizedArrow ((T.transport false).transportId (s.liftObjectPath T.labels j))) =
        W.transportId (p.step T.labels) := by
  rw [← W.transportId_localizedArrow, W.toTransport.carry_transportId]
  exact congrArg W.toTransport.transportId (TermPath.ext (funext fun q =>
    D.graphExterior.fill_exteriorTerm (p := (q.val, t)) ⟨q.prop, ht⟩ T.labels (c _ q.prop) (p _ q.prop).regularTime))

end StationaryHomotopy

variable [HasMovieOperations] {K : BallOperations} {B : Graph.MovieEvaluation K O}
  {W : CollisionTransport T}

lemma TransportSquare.stationaryHomotopy (D : StationaryHomotopy w unitIntervalSet l r v)
    (i : CommonRegularEnds b w l r)
    {z z' : Arrow T.laurent b.cylinderSite}
    (s₀ : RepresentsSegment B W (i.regularEnds zero01) (D.row zero01).graphSlab z)
    (s₁ : RepresentsSegment B W (i.regularEnds one01) (D.row one01).graphSlab z') :
    TransportSquare W i.low i.high z z' := by
  have ml : l ∈ Icc l r := ⟨le_rfl, i.le⟩
  have mr : r ∈ Icc l r := ⟨i.le, le_rfl⟩
  obtain ⟨x, y, a, roll, plays⟩ := D.season K
    (show IsCompact (Icc (0 : ℝ) 1) from isCompact_Icc) (isConnected_Icc (α := ℝ) zero_le_one) i.le
    (fun _ h => (i.low _ h).regularTime) (fun _ h => (i.high _ h).regularTime)
  obtain ⟨u, p, rfl⟩ := s₀
  obtain ⟨u', q, rfl⟩ := s₁
  have p₀ := plays _ zero01
  have p₁ := plays _ one01
  have b₀ := p.integralLift (D.row zero01).graphSlab p₀
  have b₁ := q.integralLift (D.row one01).graphSlab p₁
  have glass := D.graphExterior.planarPair D.still ⟨zero01, ml⟩ ⟨one01, mr⟩ p₀.left p₁.right
  have e := (IntegralLift.trace B T roll.endPath).route.join b₀.route
  have e' := b₁.route.join (IntegralLift.trace B T roll.startPath).route
  unfold TransportSquare
  rw [← D.carry_sliceTransport W _ mr roll.endPath (fun q h => (plays q h).right),
    ← D.carry_sliceTransport W _ ml roll.startPath (fun q h => (plays q h).left)]
  apply D.carries W i _ _ _ _ e e'
  rw [← T.localizedArrow_mul e, ← T.localizedArrow_mul e', IntegralLift.whisker roll b₀ b₁ glass]

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
