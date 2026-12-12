import OAI.Geometry.ExoticSphere.Sweep.RegularTimes
import OAI.Geometry.Skein.CylinderMovie.LocalSupport

/-!
Realize the graph of a height function as a movie and restrict it to time intervals with controlled
exterior.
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

variable {Y : Manifold.Collars.OrientedManifold 2} {b : MarkedSurface Y}
  {g : FramedInsertion.Graph Y.toOpenManifold} {t : OpenUnit}
  {k : ℕ} {A : OpenManifold k} {s : Set A.X} {D : GraphFamily A Y.toOpenManifold}

abbrev MarkedSurface.emptyAuxiliary (b : MarkedSurface Y) := b.wire.fiber 1

lemma MarkedSurface.vacancy_lays (b : MarkedSurface Y) : frame b.emptyAuxiliary = 0 :=
  RegularTangle.weightZero_weightZero _ _ one_ne_zero

section
open Skein.BallGerm
variable (K : BallOperations)

def preview (g : FramedInsertion.Graph Y.toOpenManifold) : Picture K Y.cylinder :=
  ⟨makeField g.frame 1,[]⟩

lemma spread {G} (h : Graph.Smoothly A G)
    (w : A.X → (CylinderMovie.cylinder Y.cylinder).X → LocalPhases) :
    DiagramFamily .bare A s w (preview K ∘ G) :=
  .of
    (fun _ _ _ m => (List.not_mem_nil m).elim)
    (fun _ _ => List.nodup_nil)
    (fun _ _ _ _ _ => rfl)
    (fun _ hp x _ => ⟨h.family (_, x) hp, fun _ => rfl, by simp⟩)
    ⟨[], fun _ _ => rfl, fun _ m => (List.not_mem_nil m).elim⟩

lemma thick (w : (CylinderMovie.cylinder Y.cylinder).X → LocalPhases) :
    Admissible .bare w (preview K g) :=
  (spread K (s := Set.univ) (A := R) g.smoothly_const (fun _ => w)).admissible (0 : ℝ) trivial

lemma RegularTime.movie_regular (h : RegularTime g t) : CylinderMovie.Regular (preview K g) t :=
  fun x =>
    ⟨by rintro ⟨_,m,_⟩; exact List.not_mem_nil m,
     fun m => (g.slice_regular ((g.mem_supp (x, t)).mp m)).mpr
       (fun z => h ⟨x.1, ((g.mem_supp (x, t)).mp m).1, z⟩)⟩

lemma preview_still (b : MarkedSurface Y) {z} (h : ¬g.Hit z) :
    (preview K g).field z = still b.emptyAuxiliary z := by
  refine Fiber.ext ?_ ?_
  · change g.frame z = ((frame b.emptyAuxiliary) z.1).comp _
    rw [g.off h, b.vacancy_lays]
    rfl
  · change 1 = b.emptyAuxiliary.phase z.1 / 1
    rw [b.emptyAuxiliary.phase_one, div_one]
    rfl

variable [CompactSpace Y.X]

def graphMovie (b : MarkedSurface Y) (g : FramedInsertion.Graph Y.toOpenManifold) :
    Movie K b.emptyAuxiliary b.emptyAuxiliary :=
  ⟨preview K g, thick K _, by
    obtain ⟨l, u, w⟩ := three_ends.mp (g.compact.compl_mem_cocompact)
    exact ⟨l.mono fun _ i x => preview_still K b (mt (g.mem_supp _).mpr (i x)),
      u.mono fun _ i x => preview_still K b (mt (g.mem_supp _).mpr (i x)),
      w.mono fun _ i t => preview_still K b (mt (g.mem_supp _).mpr (i t))⟩⟩

theorem rolling (b : MarkedSurface Y) {G : A.X → FramedInsertion.Graph Y.toOpenManifold}
    (h : Graph.Smoothly A G) (cs : IsCompact s) :
    PictureFamily A s (graphMovie K b ∘ G) := by
  obtain ⟨L, c, v⟩ := (h.compact cs).2
  obtain ⟨l, u, w⟩ := three_ends.mp c.compl_mem_cocompact
  have step p (hp : p ∈ s) z (hz : z ∉ L) : ¬(G p).Hit z :=
    fun i => hz (v p hp (((G p).mem_supp z).mpr i))
  exact ⟨.const _, .const _, spread K h _,
    l.mono fun _ i p hp x => preview_still K b (step p hp _ (i x)),
    u.mono fun _ i p hp x => preview_still K b (step p hp _ (i x)),
    w.mono fun _ i p hp t => preview_still K b (step p hp _ (i t))⟩

end

section

lemma sliceObject_smoothFamily (b : MarkedSurface Y) [CompactSpace Y.X] (cs : IsCompact s)
    (n : ∀ p ∈ s, RegularTime (D.g p) (D.time p))
    {P : Topology.Prism} {f} (m : SmoothChangeOn (vec P.E) A P.s s f)
    (x : P → ColoredTangle b.cylinderSite) (e : ∀ q, (x q).profile = D.weightedFrame b (f q.val)) :
    ColoredTanglePlot x := by
  constructor
  · intro c
    obtain ⟨z, k, h⟩ := (D.tail b cs c).dress ⟨b.wire.fiber c⟩
      (fun p hp y => GraphFamily.regularWire_weightedFrame b ((n p hp).noncritical y) c)
    have eq : (fun q => (x q).fiber c) = (fun q => z (f q.val)) :=
      funext fun q => frame_ext (((congrFun (e q) c).trans (h _ (m.maps q.prop)).symm))
    rw [eq]
    exact (k.reparam m).family.plot
  · apply (b.stack_few D.slice s).subset
    intro c mbr
    by_contra j
    exact mbr (funext fun q =>
      (congrFun (e q) c).trans (by_contra fun hz => j ⟨_, m.maps q.prop, hz⟩))

end

section
variable [CompactSpace Y.X]

lemma RegularTime.has_sliceObject (b : MarkedSurface Y) (h : RegularTime g t) :
    ∃ x : ColoredTangle b.cylinderSite, x.profile = b.frameWithBackground g t := by
  have ne : t ∈ ({t} : Set OpenUnit) := rfl
  have d := (GraphFamily.clock g).tail b (s := ({t} : Set OpenUnit)) isCompact_singleton
  choose z k using fun c => (d c).as_act ne ⟨b.wire.fiber c⟩
    (fun y => (GraphFamily.regularWire_weightedFrame (D := GraphFamily.clock g) b (h.noncritical y) c).slice ne)
  refine ⟨⟨z, ?_⟩, funext k⟩
  exact (b.stack_few (GraphFamily.clock g).slice {t}).subset
    (fun c m => ⟨t, ne, mt ((k c).trans ·) m⟩)

def RegularTime.sliceObject (b : MarkedSurface Y) (h : RegularTime g t) :=
  (h.has_sliceObject b).choose

lemma RegularTime.sliceObject_w (b : MarkedSurface Y) (h : RegularTime g t) :
    (h.sliceObject b).profile = b.frameWithBackground g t :=
  (h.has_sliceObject b).choose_spec

def RegularSlice.sliceObject (h : RegularSlice b g t) : RegularTangle b.cylinderSite :=
  ⟨h.regularTime.sliceObject b, by rw [RegularTime.sliceObject_w]; exact h.disjointColors⟩

lemma RegularSlice.sliceObject_w (h : RegularSlice b g t) :
    h.sliceObject.profile = b.frameWithBackground g t :=
  h.regularTime.sliceObject_w b

end

/-- Boundary slices. -/
def Before (g : FramedInsertion.Graph Y.toOpenManifold) (t : OpenUnit) := ∀ y, t < g.height y

def After (g : FramedInsertion.Graph Y.toOpenManifold) (t : OpenUnit) := ∀ y, g.height y < t

def Blank (g : FramedInsertion.Graph Y.toOpenManifold) (t : OpenUnit) := ∀ y, t ≠ g.height y

lemma Before.blank (h : Before g t) : Blank g t := fun y => (h y).ne

lemma After.blank (h : After g t) : Blank g t := fun y => (h y).ne'

lemma Before.mono (h : Before g t) {u} (m : u ≤ t) : Before g u :=
  fun y => m.trans_lt (h y)

lemma After.mono (h : After g t) {u} (m : t ≤ u) : After g u :=
  fun y => (h y).trans_le m

lemma Blank.regularSlice (b : MarkedSurface Y) (h : Blank g t) : RegularSlice b g t :=
  ⟨by rintro ⟨y, e, _⟩; exact h y e, fun y _ => h y⟩

lemma Blank.off (h : Blank g t) (x) : ¬g.Hit (x, t) :=
  fun m => h _ m.1

lemma Blank.slice (h : Blank g t) : g.slice t = 0 :=
  funext fun x => by_contra fun m => h.off x ((g.slice_supp x t).mp m)

lemma Blank.weightedFrame (b : MarkedSurface Y) (h : Blank g t) :
    b.frameWithBackground g t = b.wire.profile := by
  rw [MarkedSurface.frameWithBackground, h.slice, b.stack_lone]

variable [CompactSpace Y.X] (K : BallOperations)

lemma Blank.sliceObject (b : MarkedSurface Y) (h : Blank g t) :
    (h.regularSlice b).sliceObject = b.wire :=
  RegularTangle.by_w ((h.regularSlice b).sliceObject_w.trans (h.weightedFrame b))

lemma Before.early (b : MarkedSurface Y) (h : Before g t) :
    InitialSlice (graphMovie K b g) t :=
  ⟨fun _ m => ((h.mono m).blank.regularSlice b).regularTime.movie_regular K,
   fun _ m x => preview_still K b ((h.mono m).blank.off x)⟩

lemma After.late (b : MarkedSurface Y) (h : After g t) :
    FinalSlice (graphMovie K b g) t :=
  ⟨fun _ m => ((h.mono m).blank.regularSlice b).regularTime.movie_regular K,
   fun _ m x => preview_still K b ((h.mono m).blank.off x)⟩

lemma time_bracket_family {G : A.X → FramedInsertion.Graph Y.toOpenManifold}
    (h : Graph.Smoothly A G) (cs : IsCompact s) (a b : OpenUnit) :
    ∃ l u, l < a ∧ b < u ∧ l < u ∧
      ∀ p ∈ s, Before (G p) l ∧ After (G p) u := by
  let L : Set OpenUnit :=
    insert a (insert b ((fun z => (G z.1).height z.2) '' (s ×ˢ univ)))
  have c : IsCompact L :=
    (((cs.prod isCompact_univ).image
      (continuous_iff_continuousAt.mpr fun z => (h.height z).continuous)).insert b).insert a
  have m : L.Nonempty := ⟨a, .inl rfl⟩
  obtain ⟨x, _, hx⟩ := c.exists_isLeast m
  obtain ⟨y, _, hy⟩ := c.exists_isGreatest m
  obtain ⟨t, t₀, tx⟩ := exists_between x.property.1
  let l : OpenUnit := ⟨t, t₀, tx.trans x.property.2⟩
  obtain ⟨v, yv, v₁⟩ := exists_between y.property.2
  let u : OpenUnit := ⟨v, y.property.1.trans yv, v₁⟩
  have q {z} (hz : z ∈ L) : l < z ∧ z < u :=
    ⟨lt_of_lt_of_le tx (hx hz), lt_of_le_of_lt (hy hz) yv⟩
  obtain ⟨la, au⟩ := q (.inl rfl)
  refine ⟨l, u, la, (q (.inr (.inl rfl))).2, la.trans au, ?_⟩
  intro p hp
  exact ⟨fun z => (q (.inr (.inr ⟨(p, z), ⟨hp, trivial⟩, rfl⟩))).1,
    fun z => (q (.inr (.inr ⟨(p, z), ⟨hp, trivial⟩, rfl⟩))).2⟩

lemma time_bracket (g : FramedInsertion.Graph Y.toOpenManifold) (a b : OpenUnit) :
    ∃ l u, l < a ∧ b < u ∧ l < u ∧ Before g l ∧ After g u := by
  obtain ⟨l, u, x, y, z, p⟩ := time_bracket_family (A := R) g.smoothly_const
    (s := ({0} : Set ℝ)) isCompact_singleton a b
  exact ⟨l, u, x, y, z, p (0 : ℝ) rfl⟩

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

variable {M N T : Manifold.Collars.CollaredPiece 2} {a : WeightedTangle.Site N}
  {c : WeightedTangle.Site M}
  {t : UnitWeightSite N} {u : UnitWeightSite T}

abbrev UnitWeightSite.label (t : UnitWeightSite N) := DecoratedTangle t.site.boundary

abbrev UnitWeightSite.withWeightOne (t : UnitWeightSite N) (x : t.label) :=
  RegularTangle.withWeight t.mono_site x

lemma UnitWeightSite.dip_focused (x : t.label) : (t.withWeightOne x).fiber 1 = x :=
  frame_ext (RegularTangle.withWeight_w _ x)

structure MountedWindow (t : UnitWeightSite N) (c : WeightedTangle.Site M) where
  d : Embedding N M
  f : UnaryFan t.site c

abbrev MountedWindow.op (v : MountedWindow t c) : Unary t.site.boundary (c.fiber 1) :=
  v.f.fiber 1

abbrev MountedWindow.exit (v : MountedWindow t c) (x : t.label) : ColoredTangle c :=
  v.f.regularOp (fun _ => (t.withWeightOne x).toColoredTangle)

lemma MountedWindow.focused (v : MountedWindow t c) (x : t.label) :
    (v.exit x).fiber 1 = applyUnary v.op x := by
  change applyUnary _ ((t.withWeightOne x).fiber 1) = _
  rw [t.dip_focused]

abbrev MonochromeFan (a : WeightedTangle.Site N) (c : WeightedTangle.Site M) :=
  RegularOp (L := unary N) (fun _ => a) c

abbrev insertUnaryFan {b : WeightedTangle.Site T} (k : UnaryFan a c) (g : UnaryFan b a) :
    UnaryFan b c :=
  k.graft (fun _ => b) wholeSplitter (fun _ => g)

lemma panel_ext {q q' : Embedding N M} (e : q.f = q'.f) : q = q' := by
  cases q; cases q'; cases e; rfl

lemma graft_stationary {b : WeightedTangle.Site T} {k : UnaryFan a c} {g : UnaryFan b a}
    {w : Profile M} {d : Embedding N M} {q : Embedding T N} {e : Embedding T M}
    (h : CapturesExterior w d k)
    (i : CapturesExterior (fun r => pullFrame (Inner N) d.f (w r)) q g)
    (factor : ∀ x, d.f (q.f x) = e.f x) :
    CapturesExterior w e (insertUnaryFan k g) := by
  have n := k.nested (fun _ => b) wholeSplitter (fun _ => g.toColoredOp)
  have kd : k.placements () = d := congrFun h.panel ()
  have gq : g.placements () = q := congrFun i.panel ()
  have p : (insertUnaryFan k g).placements = sole e := by
    funext _
    refine panel_ext (funext fun x => (n () () x).trans ?_)
    rw [kd, gq, factor]
  refine ⟨p, ?_⟩
  intro r y hy
  rcases k.orOuter y with m | ⟨⟨⟩,z,rfl⟩
  · exact (k.pasted_out (fun _ => g.profile) _ m).trans
      (h.ext r (h.panel ▸ m))
  rw [← p] at hy
  apply (k.localDiffeoAt () z).cancel.mp
  change pullFrame (Inner N) (k.placements ()).f (k.paste (fun _ => g.profile) r) z = _
  rw [k.pasted_read, kd]
  have mz := (n.exterior_iff wholeSplitter).mp hy
  exact i.ext r (i.panel ▸ mz)

abbrev MonoMountedWindow (v : MountedWindow t c) :=
  SupportedAt 1 v.f.profile

lemma mono_mountedWindow {v : MountedWindow t c} {w}
    (ice : CapturesExterior w v.d v.f) (a : SupportedAt 1 w) : MonoMountedWindow v :=
  fun r n => by rw [ice.img,a _ n]; exact indicator_zero _ _

section
variable {v : MountedWindow u t.site}

abbrev MonoMountedWindow.monochromeFan (m : MonoMountedWindow v) : MonochromeFan u.site t.site :=
  ⟨v.f, SupportedAt.disjointWeights m⟩

lemma MonoMountedWindow.filled (m : MonoMountedWindow v) (x) :
    m.monochromeFan.filled (fun _ => u.withWeightOne x) = t.withWeightOne (applyUnary v.op x) := by
  refine RegularTangle.by_w (funext fun r => ?_)
  rcases eq_or_ne r 1 with rfl | n
  · exact (congrArg frame (v.focused x)).trans (RegularTangle.withWeight_w t.mono_site _).symm
  · exact (RegularOp.supportedAt_filled (A := m.monochromeFan) (x := fun _ => u.withWeightOne x) m
      (fun _ => RegularTangle.withWeight_supportedAt _ x) _ n).trans (RegularTangle.withWeight_supportedAt _ _ _ n).symm

lemma MonoMountedWindow.pack (m : MonoMountedWindow v) :
    m.monochromeFan.pack = v.op := by
  let x : u.label := u.site.realizable.choose 1
  refine Insertion.insertionSample_ext (v.f.placements_eq 1).symm (fun _ => (u.withWeightOne x).all)
    ?_
  rw [m.monochromeFan.pack_act (fun _ => u.withWeightOne x), m.filled]
  simp only [UnitWeightSite.withWeightOne, RegularTangle.all_withWeight]

end

variable {k : ℕ} {A : OpenManifold k} {s : Set A.X}

abbrev MovingExterior (A : OpenManifold k) (s : Set A.X) (w : A.X → Profile M)
    (v : A.X → MountedWindow t c) :=
  ExteriorFamily A s w t (MountedWindow.d ∘ v) (MountedWindow.f ∘ v)

abbrev operationFamily {X : Type} (v : X → MountedWindow t c) := MountedWindow.op ∘ v

structure InnerFamily (A : OpenManifold k) (s : Set A.X) (r : A.X → MountedWindow u t.site) :
    Prop where
  mono : ∀ p ∈ s, MonoMountedWindow (r p)
  wide : InsertionFamilyOn A s (operationFamily r)
  plot {P : Topology.Prism} {f : P.E → A.X} :
    SmoothChangeOn (vec P.E) A P.s s f → AdmissibleOpPlot (fun q : P => (r (f q.val)).f)

abbrev NestedFamilies {X : Type} (s : Set X)
    (v : X → MountedWindow t c) (r : X → MountedWindow u t.site) (w : X → MountedWindow u c) :=
  ∀ p ∈ s, insertUnaryFan (v p).f (r p).f = (w p).f

lemma NestedFamilies.nest_slot {X : Type} {s : Set X} {v : X → MountedWindow t c}
    {r : X → MountedWindow u t.site} {w : X → MountedWindow u c}
    (h : NestedFamilies s v r w) (p) (hp : p ∈ s) :
    nest (v p).op (r p).op = (w p).op :=
  congrArg (fun f => f.fiber 1) (h p hp)

theorem MovingExterior.innerFamily [T2Space A.X] {W} {v : A.X → MountedWindow t c}
    {w : A.X → MountedWindow u c}
    (hv : MovingExterior A s W v) (hw : MovingExterior A s W w)
    (basin : GuardedWindow A s W u c (MountedWindow.d ∘ w))
    (lt : LiesIn s (sole ∘ MountedWindow.d ∘ w) (MountedWindow.d ∘ v))
    (cs : IsCompact s) (ns : s.Nonempty) :
    ∃ r, InnerFamily A s r ∧ NestedFamilies s v r w := by
  obtain ⟨q, b, f⟩ := hv.nestGuardedWindow basin lt ns
  obtain ⟨g, h⟩ := b.exteriorFamily cs ns
  exact ⟨fun p => ⟨q p, g p⟩,
    ⟨fun p hp => mono_mountedWindow (h.stationary p hp) (hv.unitWeight p hp),
      h.wide 1, fun j => h.plot j⟩,
    fun p hp => (graft_stationary (hv.stationary p hp) (h.stationary p hp) (f p hp ())).unique (hw.stationary p hp)⟩

lemma CapturesExterior.read {w : Profile M} {d : Embedding N M} {f : UnaryFan a c}
    (ice : CapturesExterior w d f) (r) (x) :
    pullFrame (Inner N) d.f (frame (applyUnary (f.fiber r) x)) = frame x := by
  rw [← show (f.fiber r).placements () = d from congrFun (ice.aim r) ()]
  exact congrArg Field.frame ((f.fiber r).pull_insert (fun _ => x) ())

lemma CapturesExterior.bounds {w : Profile M} {d : Embedding N M} {f : UnaryFan a c}
    (ice : CapturesExterior w d f) (r) (x) {L : Set N.inside.X}
    (h : EqOn (pullFrame (Inner N) d.f (w r)) (frame x) Lᶜ) :
    EqOn (frame (applyUnary (f.fiber r) x)) (w r) (d.f '' L)ᶜ := by
  intro y hy
  by_cases e : y ∈ Exterior (sole d)
  · exact (ice.capture r).out _ e
  obtain ⟨_, z, rfl⟩ := mem_iUnion.mp (not_not.mp e)
  apply (place_here d z).cancel.mp
  rw [ice.read]
  exact (h (fun m => hy ⟨_, m, rfl⟩)).symm

lemma fills {v : MountedWindow t c} {w}
    (ice : CapturesExterior w v.d v.f)
    (a : SupportedAt 1 (fun r => pullFrame (Inner N) v.d.f (w r)))
    {x : t.label} (h : frame (applyUnary v.op x) = w 1) :
    (v.exit x).profile = w := by
  funext r
  rcases eq_or_ne r 1 with rfl | m
  · exact (congrArg frame (v.focused x)).trans h
  have n : pullFrame (Inner N) v.d.f (w r) = frame ((t.withWeightOne x).fiber r) :=
    (a _ m).trans (RegularTangle.withWeight_supportedAt _ _ _ m).symm
  have e := ice.bounds r ((t.withWeightOne x).fiber r) (L := ∅) (fun _ _ => congrFun n _)
  rw [image_empty, compl_empty] at e
  exact funext fun _ => e trivial

variable {Y : Manifold.Collars.OrientedManifold 2} {b : MarkedSurface Y}

abbrev GraphExterior (D : GraphFamily A Y.toOpenManifold) (s : Set A.X)
    (v : A.X → MountedWindow t b.cylinderSite) :=
  MovingExterior A s (D.weightedFrame b) v

section

variable {D : GraphFamily A Y.toOpenManifold} {v : A.X → MountedWindow t b.cylinderSite} {p : A.X}

lemma GraphExterior.localWindow (K : BallOperations) (h : GraphExterior D s v) :
    LocalWindow A s (preview K ∘ D.g) D.time (operationFamily v) := by
  let x : t.label := t.site.realizable.choose 1
  obtain ⟨L, c, e⟩ := mem_cocompact.mp (h.nest 1 x)
  refine ⟨h.wide 1, x, L, c, ?_⟩
  intro p hp
  have ice := h.stationary p hp
  refine ⟨by rintro _ ⟨_, m, _⟩; exact (List.not_mem_nil m).elim, ?_⟩
  have eq := ice.bounds 1 x (L := L)
    (fun _ hz => e hz p hp)
  have a : frameMap (operationFamily v p) = (v p).d.f :=
    congrArg Manifold.Collars.OrientedEmbedding.f (congrFun (ice.aim 1) ())
  rw [a]
  rw [show D.weightedFrame b p 1 = D.slice p from b.stack_1 _] at eq
  intro z hz
  refine Fiber.ext (eq hz).symm ?_
  exact (div_one _).trans (congrFun (applyUnary (operationFamily v p) x).phase_one z).symm

lemma GraphExterior.caught (h : GraphExterior D s v) (hp : p ∈ s)
    {z} (hz : D.criticalPoint p z) : z ∈ range (v p).d.f := by
  let x : t.label := t.site.realizable.choose 1
  obtain ⟨L, c, e⟩ := mem_cocompact.mp (h.nest 1 x)
  have eq := (h.stationary p hp).bounds 1 x (L := L) (fun _ hy => e hy p hp)
  rw [show D.weightedFrame b p 1 = D.slice p from b.stack_1 _] at eq
  by_contra n
  refine noncritical_of_regularWire ?_ hz
  have m : ((v p).d.f '' L)ᶜ ∈ 𝓝 z :=
    (c.image (continuous_iff_continuousAt.mpr
      (fun y => (place_here (v p).d y).smoothAt.continuous))).isClosed.isOpen_compl.mem_nhds
        (fun y => n (image_subset_range _ _ y))
  exact ((applyUnary (v p).op x).compatible z).regularFrame.congr
    (eventually_of_mem m (fun _ hy => eq hy))

end

def RealizesSlice (g : FramedInsertion.Graph Y.toOpenManifold) (r : OpenUnit)
    (v : MountedWindow t b.cylinderSite) (x : t.label) :=
  frame (applyUnary v.op x) = g.slice r

lemma RealizesSlice.unique {g : FramedInsertion.Graph Y.toOpenManifold} {r : OpenUnit}
    {v : MountedWindow t b.cylinderSite} {x y}
    (h : RealizesSlice g r v x) (k : RealizesSlice g r v y) : x = y :=
  applyUnary_injective _ (frame_ext (h.trans k.symm))

section

variable {D : GraphFamily A Y.toOpenManifold} {v : A.X → MountedWindow t b.cylinderSite} {p q : A.X}
  {x y : t.label}

lemma GraphExterior.scan (h : GraphExterior D s v) (hp : p ∈ s)
    (e : RealizesSlice (D.g p) (D.time p) (v p) x) :
    frame x = pullColoredFrame (MountedWindow.d ∘ v) (D.weightedFrame b) p 1 := by
  rw [← (h.stationary p hp).read 1 x, pullColoredFrame, show D.weightedFrame b p 1 =
      _ from b.stack_1 _, ← e]
  rfl

lemma GraphExterior.exit (h : GraphExterior D s v) (hp : p ∈ s)
    (e : RealizesSlice (D.g p) (D.time p) (v p) x) :
    ((v p).exit x).profile = D.weightedFrame b p :=
  Graph.fills (h.stationary p hp) (h.unitWeight p hp) (e.trans (b.stack_1 _).symm)

lemma GraphExterior.disjointColors (h : GraphExterior D s v) (hp : p ∈ s)
    (m : RegularSlice b (D.g p) (D.time p)) :
    DisjointWeights (v p).f.profile :=
  (h.stationary p hp).disjointColors m.disjointColors

lemma GraphExterior.sliceObject [CompactSpace Y.X] (h : GraphExterior D s v) (hp : p ∈ s)
    (e : RealizesSlice (D.g p) (D.time p) (v p) x)
    (m : RegularTime (D.g p) (D.time p)) :
    (v p).exit x = m.sliceObject b :=
  ColoredTangle.by_profile ((h.exit hp e).trans (m.sliceObject_w b).symm)

lemma GraphExterior.planarPair (h : GraphExterior D s v)
    (still : LocalPlanarPairs s (D.weightedFrame b) t (MountedWindow.d ∘ v)) (hp : p ∈ s)
      (hq : q ∈ s)
    (e : RealizesSlice (D.g p) (D.time p) (v p) x)
    (f : RealizesSlice (D.g q) (D.time q) (v q) y) :
    PlanarPair x y :=
  still _ hp _ hq _ _ (h.scan hp e) (h.scan hq f)

end

variable {g : FramedInsertion.Graph Y.toOpenManifold} {l r : OpenUnit}

abbrev GraphSlab (g : FramedInsertion.Graph Y.toOpenManifold) (l r : OpenUnit)
    (v : OpenUnit → MountedWindow t b.cylinderSite) :=
  GraphExterior (GraphFamily.clock g) (Icc l r) v

variable {v : OpenUnit → MountedWindow t b.cylinderSite}

lemma GraphSlab.sub (h : GraphSlab g l r v) {l' r' : OpenUnit} (incl : Icc l' r' ⊆ Icc l r) :
    GraphSlab g l' r' v :=
  h.reparam (r := id) ⟨incl, fun _ _ => smoothAt_id.smoothGermWithin⟩

lemma GraphSlab.view [CompactSpace Y.X] (K : BallOperations) (h : GraphSlab g l r v) :
    View (graphMovie K b g).val (Icc l r) (operationFamily v) :=
  h.localWindow K

section
variable [CompactSpace Y.X] {K : BallOperations} {x y : t.label}

/-- Movie witness. -/
abbrev RealizesMovie (g : FramedInsertion.Graph Y.toOpenManifold) (l r : OpenUnit)
    (v : OpenUnit → MountedWindow t b.cylinderSite)
    (a : Movie K x y) :=
  CarriesOn (graphMovie K b g) (operationFamily v) l r a

lemma GraphSlab.realizesMovie (K : BallOperations) (h : GraphSlab g l r v)
    (le : l ≤ r) (cl : RegularTime g l) (cr : RegularTime g r) :
    ∃ x y : t.label, ∃ a : Movie K x y, RealizesMovie g l r v a :=
  (h.view K).has_clip (cl.movie_regular K) (cr.movie_regular K) le

variable {a : Movie K x y}

lemma RealizesMovie.left (p : RealizesMovie g l r v a) : RealizesSlice g l (v l) x :=
  congrArg frame p.start

lemma RealizesMovie.right (p : RealizesMovie g l r v a) : RealizesSlice g r (v r) y :=
  congrArg frame p.finish

lemma RealizesMovie.nil (p : RealizesMovie g l r v a) : a.val.labeledGerms = [] :=
  p.pins_nil (by rintro _ ⟨_, m, _⟩; exact (List.not_mem_nil m).elim)

lemma RealizesMovie.exists_tracingPath (p : RealizesMovie g l r v a) (h : GraphSlab g l r v)
    (cool : ∀ d ∈ Icc l r, RegularTime g d) :
    ∃ j : ObjectPath x y, ConstantNearEnds j.curve ∧ Traces (j.curve ∘ Subtype.val) a.val ∧
      ∀ s, RealizesSlice g (clipTime l r s) (v (clipTime l r s)) (j.curve s) := by
  obtain ⟨j, c, d, e⟩ := (h.view K).carriesOn_smooth p (fun _ m => (cool _ m).movie_regular K)
  exact ⟨j, c, d, fun s => congrArg frame (e s)⟩

end

structure StationaryExterior (D : GraphFamily A Y.toOpenManifold) (s : Set A.X)
    (v : A.X → MountedWindow t b.cylinderSite) :
    Prop where
  graphExterior : GraphExterior D s v
  still : LocalPlanarPairs s (D.weightedFrame b) t (MountedWindow.d ∘ v)

lemma StationaryExterior.reparam {D : GraphFamily A Y.toOpenManifold}
    {v : A.X → MountedWindow t b.cylinderSite}
    (h : StationaryExterior D s v) {l : ℕ} {B : OpenManifold l} {s' : Set B.X} {f : B.X → A.X}
    (g : SmoothChangeOn B A s' s f) (E : GraphFamily B Y.toOpenManifold)
    (e : E.weightedFrame b = D.weightedFrame b ∘ f) :
    StationaryExterior E s' (v ∘ f) := by
  refine ⟨?_, ?_⟩
  · unfold GraphExterior
    rw [e]
    exact h.graphExterior.reparam g
  · rw [e]
    exact h.still.reindex g.maps

theorem StationaryWindow.stationaryExterior [T2Space A.X] {D : GraphFamily A Y.toOpenManifold} {d}
    (h : StationaryWindow A s (D.weightedFrame b) t b.cylinderSite d) (cs : IsCompact s) (ns : s.Nonempty) :
    ∃ v : A.X → MountedWindow t b.cylinderSite, StationaryExterior D s v ∧ MountedWindow.d ∘ v = d := by
  obtain ⟨f, hf⟩ := h.guardedWindow.exteriorFamily cs ns
  exact ⟨fun p => ⟨d p, f p⟩, ⟨hf, h.still⟩, rfl⟩

abbrev StationarySlab (g : FramedInsertion.Graph Y.toOpenManifold) (l r : OpenUnit)
    (v : OpenUnit → MountedWindow t b.cylinderSite) :=
  StationaryExterior (GraphFamily.clock g) (Icc l r) v

lemma StationarySlab.graphSlab (h : StationarySlab g l r v) : GraphSlab g l r v := h.graphExterior

lemma StationarySlab.sub (h : StationarySlab g l r v) {l' r' : OpenUnit}
    (incl : Icc l' r' ⊆ Icc l r) :
    StationarySlab g l' r' v :=
  h.reparam (f := id) ⟨incl, fun _ _ => smoothAt_id.smoothGermWithin⟩ _ rfl

lemma StationarySlab.planarPair [CompactSpace Y.X] {K : BallOperations}
    (h : StationarySlab g l r v) {x y : t.label} {a : Movie K x y}
    (p : RealizesMovie g l r v a) :
    PlanarPair x y :=
  h.graphSlab.planarPair h.still ⟨le_rfl, p.le⟩ ⟨p.le, le_rfl⟩ p.left p.right

/-- Family of all-time sweeps. -/
structure GraphHomotopy (A : OpenManifold k) (Y : Manifold.Collars.OrientedManifold 2) where
  g : A.X → FramedInsertion.Graph Y.toOpenManifold
  smooth : Graph.Smoothly A g

abbrev GraphHomotopy.graphFamily (w : GraphHomotopy A Y) :
    GraphFamily (A.prod openUnitInterval) Y.toOpenManifold :=
  ⟨w.g ∘ Prod.fst, Prod.snd, w.smooth.comp (fun _ => smoothAt_fst), fun _ => smoothAt_snd⟩

abbrev GraphHomotopy.comp (w : GraphHomotopy A Y) {l : ℕ} {B : OpenManifold l}
    {f : B.X → A.X} (h : ∀ q, SmoothAt B A f q) : GraphHomotopy B Y :=
  ⟨w.g ∘ f, w.smooth.comp h⟩

abbrev restrictParameter {X Z : Type} (v : X × OpenUnit → Z) (p) := fun d => v (p, d)

abbrev StationaryHomotopy (w : GraphHomotopy A Y) (s : Set A.X) (l r : OpenUnit)
    (v : A.X × OpenUnit → MountedWindow t b.cylinderSite) :=
  StationaryExterior w.graphFamily (s ×ˢ Icc l r) v

namespace StationaryHomotopy

variable {w : GraphHomotopy A Y} {v : A.X × OpenUnit → MountedWindow t b.cylinderSite}

lemma row (h : StationaryHomotopy w s l r v) {p : A.X} (hp : p ∈ s) :
    StationarySlab (w.g p) l r (restrictParameter v p) :=
  h.reparam (f := fun z => (p, z))
    ⟨fun _ m => ⟨hp, m⟩, fun _ _ => ((smoothAt_const p).pair smoothAt_id).smoothGermWithin⟩
    _ rfl

lemma comp (h : StationaryHomotopy w s l r v) {n : ℕ} {B : OpenManifold n}
    {f : B.X → A.X} {s' : Set B.X} (g : ∀ q, SmoothAt B A f q) (m : MapsTo f s' s) :
    StationaryHomotopy (w.comp g) s' l r (v ∘ Prod.map f id) :=
  h.reparam
    ⟨fun _ i => ⟨m i.1, i.2⟩, fun _ _ => (((g _).comp smoothAt_fst).pair
          smoothAt_snd).smoothGermWithin⟩
    _ rfl

variable [CompactSpace Y.X]

theorem season (h : StationaryHomotopy w s l r v) (K : BallOperations)
    (cs : IsCompact s) (co : IsConnected s) (le : l ≤ r)
    (cl : ∀ p ∈ s, RegularTime (w.g p) l) (cr : ∀ p ∈ s, RegularTime (w.g p) r) :
    ∃ (x y : A.X → t.label) (a : ∀ p, Movie K (x p) (y p)),
      PictureFamily A s a ∧ ∀ p ∈ s, RealizesMovie (w.g p) l r (restrictParameter v p) (a p) := by
  have mk (p) : ∃ (x y : t.label) (a : Movie K x y),
      p ∈ s → RealizesMovie (w.g p) l r (restrictParameter v p) a := by
    by_cases hp : p ∈ s
    · obtain ⟨_, _, a, m⟩ := (h.row hp).graphSlab.realizesMovie K le (cl p hp) (cr p hp)
      exact ⟨_, _, a, fun _ => m⟩
    obtain ⟨q, hq⟩ := co.nonempty
    obtain ⟨_, _, a, _⟩ := (h.row hq).graphSlab.realizesMovie K le (cl q hq) (cr q hq)
    exact ⟨_, _, a, fun e => (hp e).elim⟩
  choose x y a plays using mk
  refine ⟨x, y, a, ?_, plays⟩
  exact (rolling K b w.smooth cs).down_clip
    (f := restrictParameter (operationFamily v)) co.isPreconnected (timed_const l) (timed_const r)
    (h.graphExterior.localWindow K) (fun _ hp _ hz => ⟨hp, hz⟩)
    (fun p hp => (plays p hp).low)
    (fun p hp => (plays p hp).high)
    (fun _ _ => le)
    (fun p hp => (plays p hp).start)
    (fun p hp => (plays p hp).finish)
    (fun p hp => (plays p hp).shows)

end StationaryHomotopy

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
