module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitNormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.EngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Preparing the static return: footprint geometry

The normalized graph is written in mixed coordinates. We place the
static amendment back in the plate by the footprint map: go to gauge
source and then through the window. In addition to the cylinder
variables `z` we include a positive scaling weight to fill out
conic fibers, and retain the passive phase `z.1.v`. The domain before
weighting is `postbox`: inclinations in core and a normal disc.

* The footprint is unambiguous up to angular decks within postbox.
* It lifts arcs through the last fee rung on band. In fact on this
  band any arc in the disc of a footprint lifts through the same
  fee, with cylinder variables in the disc at the initial ones.
  We already have the analogous statements for the window; just
  append a local inverse of the near-identity gauge source.

Further properties (axial aspect of Border; marker transport, in
particular coming from an older aura; awash) are for this particular
strategy of managing apertures through renewals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.KGrow KArith
open ZoomCalc G Harbor Set
open ZoomCalc.Cart (size)
open scoped FastAdd CourseInstances

variable [Zoom]

def yaw (φ : K) : Label K := (0, 0, (0, φ), 0)

theorem yaw_ang (x : Label K) (φ : K) :
    x + yaw φ = x.atAng x.θ (x.ψ + φ) :=
  Prod.ext (add_zero _) (Prod.ext (add_zero _)
    (Prod.ext (Prod.ext (add_zero _) rfl) (add_zero _)))

theorem yaw_to (x : Label K) (ψ : K) :
    x + yaw (ψ-x.ψ) = x.atAng x.θ ψ := by
  rw [yaw_ang, add_sub_cancel]

variable [Request] [Design] [Forecast]

namespace Wave
open scoped KSolve

variable {a : Wave} {C : Gauge} {x : Label K} {z y : Cylinder K}

abbrev crate (a : Wave) := a.w 12
abbrev packing (a : Wave) := a.w 240
abbrev returnFee (a : Wave) := a.w 400

def postbox (a : Wave) := slab a.core ×ˢ disc a.crate (0 : NK)

theorem postbox_zero (hx : x ∈ slab a.core) : (x, (0 : NK)) ∈ a.postbox := ⟨hx, mem_disc_self⟩

theorem postbox_shift (hz : z ∈ a.postbox) {k : Label K} (h : k.c = 0) :
    byLabel k z ∈ a.postbox :=
  ⟨show z.1.c + k.c ∈ a.core by rw [h, add_zero]; exact hz.1, hz.2⟩

theorem core_segment {u v t : K} (hu : u ∈ a.core) (hv : v ∈ a.core) (ht : t ∈ Icc 0 1) :
    u + t * (v-u) ∈ a.core := by
  obtain ⟨x, ⟨l, r⟩, hu⟩ := hu
  obtain ⟨y, ⟨l', r'⟩, hv⟩ := hv
  have s : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  refine ⟨x+t*(y-x), ⟨by karith [s*l, ht.1*l'], by karith [s*r, ht.1*r']⟩, ?_⟩
  have p := Price.one.of_le ht.1 ht.2
  rw [mem_disc, add_sub_add_comm, ← mul_sub, sub_sub_sub_comm v]
  have g := p.mul_high ((mem_disc.mp hv).sub (mem_disc.mp hu))
  rw [zero_add] at g
  exact (mem_disc.mp hu).add g

theorem postbox_segment (hz : z ∈ a.postbox) (hy : y ∈ a.postbox)
    (t) (ht : t ∈ Icc (0 : K) 1) :
    z + t • (y-z) ∈ a.postbox := by
  have s := (mem_disc.mp hy.2).sub (mem_disc.mp hz.2)
  rw [sub_sub_sub_cancel_right] at s
  have g := (Price.one.of_le ht.1 ht.2).smul_high s
  rw [zero_add] at g
  refine ⟨core_segment hz.1 hy.1 ht, disc_subset hz.2 ?_⟩
  exact mem_disc.mpr (show High _ (z.2 + t • (y.2-z.2) - z.2) by rwa [add_sub_cancel_left])

variable [Block] [Bell] [AlmanacTables]
variable [Morn] [Shed] [Legacy]

structure Rigged (a : Wave) (C : Gauge) : Prop where
  h : a.Valid
  light : Engine.Light a.packing (a.d 640) a.core C
  gear : Engine.Gear a.packing (a.d 640) a.core C
  loop : ∀ x ∈ slab a.core, ∀ k, a.Loop k → C (x+k) = C x
  axis : ∀ x ∈ slab a.core, x.c ∈ a.axis → ∀ ψ, C (x.atAng x.θ ψ) = C x

namespace Valid
variable (h : a.Valid)
include h

theorem crate : a.crate ∈ Icc a.mist (a.w 400) :=
  ⟨by eprice [h.ladder], by eprice [a.y.pos]⟩

theorem packing : a.packing ∈ Icc a.crate (a.w 400) :=
  ⟨by eprice [h.ladder], by eprice [a.y.pos]⟩

theorem buffer {r : ℝ} (f : a.crate ≤ r) : Buffered r a.postbox := by
  intro z hz y hy
  have g := mem_disc.mp (disc_anti f hy)
  exact ⟨a.buffer_core hz.1 (g.fst.fst.mono h.crate.1), disc_subset hz.2 g.snd⟩

theorem slip_tiny :
    1e9 * a.d 640 ≤ a.d 520 ∧ a.d 520 ≤ 1e-20 ∧ a.d 640 ≤ 1e-20 := by
  rw [h.d_eq, h.d_eq]
  ksolve (dial := h.small) []

theorem unit_core (x) (hx : x ∈ slab a.core) : |x.c| ≤ 1 := by
  obtain ⟨l, r⟩ := h.core_mem hx
  exact abs_le.mpr ⟨le_trans (by karith) l, r.trans (by karith)⟩

variable [GenericTheory]

theorem rigged [EngineTheory] {r : Note} {s : K} (hs : 0 ≤ s)
    (g : a.Clear C r a.packing s) : a.Rigged C := by
  have w : Engine.Light a.packing (a.d 640) a.core C :=
    ⟨by eprice [a.y.pos], (h.dp _).pos, h.slip_tiny.2.2.trans (by karith), h.unit_core,
     fun _ hx => Set.Subset.trans (disc_anti (h.crate.1.trans h.packing.1))
       (a.buffer_core.slab hx), g.paid,
     fun x hx j hj v hv => (Small.fst (g.low x hx j hj v hv)).mono (sub_le_self _ hs)⟩
  exact ⟨h, w, EngineTheory.gear w, fun x hx k hk => (g.loop x hx k hk).1, g.axis⟩

theorem crate_n (hz : z ∈ a.postbox) : Small (a.d 520 / 2) z.2 := by
  have g := Small.disc (disc_anti h.crate.1 hz.2)
  rw [sub_zero] at g
  refine g.mono (h.mist_narrow.trans ?_)
  rw [h.d_eq, h.d_eq]
  ksolve (dial := h.small) []

theorem bench : a.postbox ⊆ Engine.bench a.core :=
  fun _ hz => ⟨hz.1, _, (h.crate_n hz).mono (by karith [h.slip_tiny.2.1]), mem_disc_self⟩

end Valid

/-! Source in the window. -/

variable [GenericTheory]

namespace Rigged
variable (g : a.Rigged C)
include g

theorem scale : Paid a.packing a.postbox C.scale :=
  Paid.mono g.gear.scale g.h.bench

theorem source : Paid a.packing a.postbox C.source :=
  Paid.mono g.gear.source g.h.bench

theorem scale_exact (hz : z ∈ a.postbox) : ExactPrice 0 (C.scale z) := by
  have k := abs_le.mp (g.gear.scale_near _ (g.h.bench hz))
  have l : C.scale z ∈ Icc 0.5 2 :=
    ⟨by karith [k, g.h.slip_tiny.2.2], by karith [k, g.h.slip_tiny.2.2]⟩
  constructor
  · kgrow [l.1, l.2]
  · kgrow [l.1]

theorem source_small (hz : z ∈ a.postbox) : Small (a.d 520 / 4) (C.source z - z) :=
  Small.mono (g.gear.source_near _ (g.h.bench hz))
    (by karith [g.h.slip_tiny.1, (g.h.dp 640).pos])

theorem source_c (hz : z ∈ a.postbox) :
    |(C.source z).1.c - z.1.c| ≤ 1e-12 :=
  (g.source_small hz).fst.fst.abs.trans (by karith [g.h.slip_tiny.2.1])

theorem tube (hz : z ∈ a.postbox) : C.source z ∈ a.tube := by
  have c := abs_le.mp (g.source_c hz)
  obtain ⟨l, r⟩ := g.h.core_mem hz.1
  refine ⟨_, ⟨by karith [c, l], by karith [c, r]⟩, ?_, mem_disc_self⟩
  have k : Small _ ((C.source z).2-z.2) := (g.source_small hz).snd
  have s := k.add (g.h.crate_n hz)
  rw [sub_add_cancel] at s
  exact s.mono (by karith [(g.h.dp 520).pos])

theorem hol (hz : z ∈ a.postbox) : Hol C.source (disc a.packing z) :=
  Paid.hol g.source (g.h.buffer g.h.packing.1) hz

variable [ArcTheory] [IntegrationTheory]

theorem precise : SizeLip (1e6 * a.d 640) (fun z => C.source z - z) a.postbox := by
  intro y hy z hz
  have k : 0 ≤ 1e6 * a.d 640 := by karith [(g.h.dp 640).pos]
  refine (size_sub_le_of_hasDifZ k (g.source.lifts.sub .id) ?_ (postbox_segment hz hy) : _)
  intro u hu v hv
  have e := (g.hol hu).at_disc mem_disc_self
  refine ⟨_, (e.sub .id).hasDifZ v, ?_⟩
  rw [e.difZ_sub .id, difZ_id]
  exact (g.gear.dsource _ (g.h.bench hu) _).trans (mul_le_of_le_one_right k hv)

theorem lip : SizeLip 0.01 (fun z => C.source z - z) a.postbox :=
  fun _ hy _ hz => (g.precise _ hy _ hz).trans (mul_le_mul_of_nonneg_right
    (by karith [g.h.slip_tiny.2.2]) (Cart.size_nonneg _))

theorem injective : InjOn C.source a.postbox := by
  simpa only [add_sub_cancel] using lip_injOn g.lip

theorem near (hz : z ∈ a.postbox) {r : ℝ} (hr : a.crate ≤ r) :
    MapsTo C.source (disc r z) (disc r (C.source z)) := by
  intro y hy
  have k := (g.lip.priceLip_zero (by karith)).high
    (g.h.buffer hr hz hy) hz (mem_disc.mp hy)
  rw [add_zero, sub_sub_sub_comm] at k
  rw [mem_disc]
  simpa only [sub_add_cancel] using k.add (mem_disc.mp hy)

theorem lift_arc (hz : z ∈ a.postbox) {r : ℝ} (hr : a.packing ≤ r)
    {u : K → Cylinder K} (hu : Arc u) (m : MapsTo u delta (disc r (C.source z))) :
    ∃ v, Arc v ∧ MapsTo v delta (disc r z) ∧ ∀ t ∈ delta, C.source (v t) = u t := by
  have s := g.h.buffer (g.h.packing.1.trans hr) hz
  have k := correct hu (fun _ x => C.source x - x)
    (fun _ hv n => (g.hol hz hv (n.mono_right (disc_anti hr))).sub hv)
    (fun _ _ => (g.source.lifts.mono s).sub .id)
    (fun _ _ => g.lip.mono s)
    (fun t ht => show u t ∈ disc r _ by rw [add_sub_cancel]; exact m ht)
  simpa only [add_sub_cancel] using k

end Rigged

omit [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] [GenericTheory] in
theorem loop_deck (a : Wave) {k} (hk : DeckLabel k) : a.Loop k :=
  ⟨hk.c, hk.θ, hk.ψ, by rw [hk.t, hk.v]; exact Round.zero⟩

/-- Footprint at unit weight. -/
def imprint (a : Wave) (C : Gauge) (z : Cylinder K) :=
  a.point (C.source z)

/-- Footprint at any weight. -/
def deliver (a : Wave) (C : Gauge) (z : Cylinder K) (i : K) :=
  Plate.zoom i (a.imprint C z)

namespace Rigged
variable (g : a.Rigged C)
include g

omit [GenericTheory] in
theorem source_loop (hz : z ∈ a.postbox) {k} (hk : a.Loop k) :
    C.scale (byLabel k z) = C.scale z ∧
    C.source (byLabel k z) = byLabel k (C.source z) := by
  have f := C.shift z k hk.c (fun x hx => g.loop x (a.buffer_core.slab hz.1 hx) k hk)
  exact ⟨f.1, f.2.1⟩

omit [GenericTheory] in
theorem source_yaw (hz : z ∈ a.postbox) (ax : z.1.c ∈ a.axis) (φ : K) :
    C.scale (byLabel (yaw φ) z) = C.scale z ∧
    C.source (byLabel (yaw φ) z) = byLabel (yaw φ) (C.source z) := by
  have f := C.shift (b := a.mist) z (yaw φ) rfl (fun x hx => by
    rw [yaw_ang]
    exact g.axis x (a.buffer_core.slab hz.1 hx) (a.buffer_axis ax (mem_disc.mp hx).fst) _)
  exact ⟨f.1, f.2.1⟩

variable [WindowTheory]

theorem imprint_loop (hz : z ∈ a.postbox) {k} (hk : a.Loop k) :
    a.imprint C (byLabel k z) = Plate.shift k.t (a.imprint C z) := by
  rw [imprint, (g.source_loop hz hk).2]
  exact (g.h.window.loop _ (g.tube hz) k hk).1.straight (FullTurn.sub hk.ψ hk.θ)

theorem deliver_loop (hz : z ∈ a.postbox) (i : K) {k} (hk : a.Loop k) :
    a.deliver C (byLabel k z) i = Plate.shift k.t (a.deliver C z i) := by
  rw [deliver, g.imprint_loop hz hk]
  rfl

theorem imprint_deck (hz : z ∈ a.postbox) {k} (hk : DeckLabel k) :
    a.imprint C (byLabel k z) = a.imprint C z := by
  rw [g.imprint_loop hz (loop_deck _ hk), hk.t, Plate.shift_zero]

theorem imprint_yaw (hz : z ∈ a.postbox) (ax : z.1.c ∈ a.axis) (φ : K) :
    a.imprint C (byLabel (yaw φ) z) = Plate.rot φ (a.imprint C z) := by
  rw [imprint, (g.source_yaw hz ax φ).2]
  have u : (C.source z).1.c ≤ 0.11 := by
    karith [show z.1.c ≤ 0.105001 from g.h.axis_mem ax, abs_le.mp (g.source_c hz)]
  exact (g.h.window.axis _ (g.tube hz) u (yaw φ) rfl rfl).1.point.trans (Plate.shift_zero _)

theorem deliver_yaw (hz : z ∈ a.postbox) (i : K) (ax : z.1.c ∈ a.axis) (φ : K) :
    a.deliver C (byLabel (yaw φ) z) i = Plate.rot φ (a.deliver C z i) := by
  rw [deliver, deliver, g.imprint_yaw hz ax, Plate.rot_zoom]

theorem imprint_band (hz : z ∈ a.postbox) : a.imprint C z ∈ Plate.band :=
  g.h.point_band (g.tube hz)

theorem radius {j} (hz : z ∈ a.postbox) (fr : a.Frame j) (i : K) :
    |j.R (a.deliver C z i).1 - z.1.c| ≤ 1e-10 := by
  have k : |j.R (a.deliver C z i).1 - (C.source z).1.c| ≤ a.d 254 / 2 :=
    (g.h.window.scene _ (g.tube hz)).here.radius _ fr.s
  exact (abs_sub_le _ (C.source z).1.c _).trans (by karith [k, g.source_c hz, g.h.signal_small])

theorem imprint_lifts : LiftsOn (a.imprint C) a.postbox :=
  g.h.window.point.lifts.comp g.source.lifts (fun _ => g.tube)

variable [ArcTheory] [IntegrationTheory]

theorem imprint_near (hz : z ∈ a.postbox) {r : ℝ} (hr : r ∈ Icc a.crate a.returnFee) :
    MapsTo (a.imprint C) (disc r z) (disc r (a.imprint C z)) :=
  (g.h.window.disc_point _ (g.tube hz) r ⟨g.h.crate.1.trans hr.1, hr.2⟩).comp (g.near hz hr.1)

theorem imprint_base (hz : z ∈ a.postbox) :
    a.imprint C z ∈ disc a.crate (a.imprint C (z.1, 0)) :=
  g.imprint_near (postbox_zero hz.1) ⟨le_rfl, g.h.crate.2⟩ (normal_pair hz.2 z.1)

variable [TrackTheory] [CartTheory] [CartMore]

theorem fiber (hz : z ∈ a.postbox) (hy : y ∈ a.postbox) (hv : z.1.v = y.1.v)
    {i j : K} (hi : 0 < i) (hj : 0 < j)
    (h : a.deliver C z i = a.deliver C y j) :
    i = j ∧ ∃ k, DeckLabel k ∧ z = byLabel k y := by
  obtain ⟨ij, k, hk, w⟩ :=
    g.h.opening.fibers g.h.window (g.tube hz) (g.tube hy) hv hi hj h
  refine ⟨ij, k, hk, g.injective hz (postbox_shift hy hk.c) ?_⟩
  exact w.trans (g.source_loop hy (loop_deck _ hk)).2.symm

omit [WindowTheory] in
/-- Arc lifting property of footprints. -/
theorem deliver_arc (hz : z ∈ a.postbox) {i : K} (hi : 0 < i) (ei : ExactPrice 0 i)
    {v : K → K} {p : K → Plate.Pt K}
    (hv : Arc v) (hp : Arc p)
    (mv : MapsTo v delta (disc a.returnFee z.1.v))
    (mp : MapsTo p delta (disc a.returnFee (a.deliver C z i))) :
    ∃ u j, Arc u ∧ Arc j ∧ MapsTo u delta (disc a.returnFee z) ∧
      ∀ t ∈ delta, 0 < j t ∧ (u t).1.v = v t ∧ a.deliver C (u t) (j t) = p t := by
  obtain ⟨w, j, hw, hj, m, f⟩ :=
    g.h.opening.arc_zoom (g.tube hz) ⟨g.h.opening.wide400, le_rfl⟩ hi ei hv hp mv mp
  obtain ⟨u, hu, n, e⟩ := g.lift_arc hz g.h.packing.2 hw m
  refine ⟨u, j, hu, hj, n, fun t ht => ?_⟩
  have r := f t ht
  rw [← e t ht] at r
  exact r

end Rigged

/-! The axis and its aura -/

variable [WindowTheory] {H : Plate.Family K} {j : Hall K}

namespace Valid
variable (h : a.Valid)
include h

omit [GenericTheory] in
theorem graph_yaw (hz : z ∈ a.tube) (l : z.1.c ≤ 0.11)
    (ax : Plate.AxialAt (H z.1.v) (a.point z)) (ψ : K) :
    a.graph H (z.1.atAng z.1.θ ψ, z.2) = a.graph H z := by
  obtain ⟨r, s⟩ := h.window.axis z hz l (yaw (ψ-z.1.ψ)) rfl rfl
  have k : a.point (z.1 + yaw (ψ-z.1.ψ), z.2) = Plate.rot (ψ-z.1.ψ) (a.point z) :=
    r.point.trans (Plate.shift_zero _)
  rw [yaw_to] at k s
  change H z.1.v _ - a.sigma _ = _
  rw [k, ax, s]
  rfl

omit [GenericTheory] in
theorem low_tier (fr : a.Frame j)
    (hz : z ∈ a.tube) (l : z.1.c ≤ 0.106) {p} (hp : p ∈ disc a.crate (a.point z)) :
    Tier j 0.11 p :=
  fr.tier ((h.window.scene z hz).near p (disc_anti h.crate.1 hp))
    (by karith [(h.steps.label hz).1, h.signal_small])
    (by karith [l, h.signal_small])

theorem border [EngineTheory] (fr : a.Frame j) (b : a.Backing H) :
    a.Border j H where
  offered := h.offered b
  lit ax := by
    constructor
    · exact fun _ hz l => h.graph_yaw hz (by karith [l])
        (ax _ _ (h.low_tier fr hz l mem_disc_self))
    · intro x hx k p hp v
      rw [Gauge.zero_source] at hp
      have l : x.c ≤ 0.105001 := h.axis_mem k
      exact ax _ _ (h.low_tier fr (h.anchor_tube hx)
        (l.trans (by karith)) hp)
  axis {C _} clear aura := by
    intro x hx k z n
    have g := h.rigged le_rfl clear
    have w := g.tube (postbox_zero hx)
    have n := disc_anti (show a.crate ≤ a.w 15 by eprice [a.y.pos]) n
    have m := disc_anti h.crate.1 n
    refine h.graph_yaw (tube_near w m) ?_
      (aura _ hx k _ (h.window.disc_point _ w _ h.crate n) _)
    have l : x.c ≤ 0.105001 := h.axis_mem k
    have d : |z.1.c - (C.source (x, 0)).1.c| ≤ 1e-8 * a.δ :=
      h.mist_small (mem_disc.mp m).fst.fst
    have r : |(C.source (x, 0)).1.c - x.c| ≤ _ := g.source_c (postbox_zero hx)
    karith [l, h.δ_small, abs_le.mp d, abs_le.mp r]

end Valid

namespace Rigged
variable (g : a.Rigged C)
include g

omit [WindowTheory] in
theorem price (hx : x ∈ slab a.core) : Price 0 (C x) := by
  have h := g.light.low x hx 0 (by decide) 0 (Small.zero 1 zero_le_one)
  rw [iterZ_zero] at h
  exact Cart.price_size.mp (Price.one.of_le (Cart.size_nonneg _)
    (h.trans (g.light.cap.trans (by karith))))

theorem transfer [EngineTheory] {A} (k : a.Rigged A) (e : a.ahead A C)
    (f : a.Aura H A) : a.Aura H C := by
  intro x hx l p hp
  have r := g.h.crate.1.trans g.h.packing.1
  have alike : Engine.Alike a.packing (a.y.x * c 120) x A C :=
    ⟨k.light.fee, by eprice [a.y.pos], bounded_price ((k.light.small x hx).trans (by karith)),
     Paid.hol k.light.paid k.light.width hx,
     Paid.hol g.light.paid g.light.width hx,
     fun _ hy => k.price (k.light.width hx hy),
     k.scale_exact (postbox_zero hx),
     fun _ hy => e _ (k.light.width hx hy)
       (a.buffer_axis l (mem_disc.mp (disc_anti r hy)).fst)⟩
  have w : C.source (x, 0) ∈ disc a.crate (A.source (x, 0)) :=
    (EngineTheory.source_face alike).fst.high (by eprice [a.y.pos])
  have t := g.h.window.disc_point _ (k.tube (postbox_zero hx)) _ g.h.crate w
  exact f x hx l p (disc_subset t hp)

/-- Axis inheritance over the marked postbox. -/
theorem axial [ArcTheory] [IntegrationTheory]
    (b : a.Backing H) (f : a.Aura H C)
    (hz : z ∈ a.postbox) (l : z.1.c ∈ a.axis) {i : K} (hi : 0 < i) (v : K) :
    Plate.AxialAt (H v) (a.deliver C z i) := by
  have s := f z.1 hz.1 l _ (g.imprint_base hz) v
  have k := g.imprint_band hz
  have r : Plate.Conic (H v) := b.joint.conic v
  intro φ
  rw [deliver, Plate.rot_zoom, r (Plate.ne_zero_of_mem_band (Plate.rot_mem_band _ k)) hi,
    r (Plate.ne_zero_of_mem_band k) hi, s]

end Rigged

/-!
## Clearance

A density contributing to the amendment has nonzero value defect
`h'` at its label. Hence it is eligible: there is a nearby glowspot.
Its actual delivery therefore satisfies the clearance test of `Vista`.

The proximity estimates must be **relative to depth** `D`, even
at depths only of order the current aperture. This comes for free:
above the edge the gauge is zero so the same derivative bound is
much more effective as we approach it. Postbox thickness itself
is negligible on the requisite scale.
-/

section
omit [WindowTheory]

namespace Valid
variable (h : a.Valid)
include h

omit [GenericTheory] in
theorem cap_core : a.peak + a.δ ∈ a.core :=
  h.mem_core ⟨by karith [h.peak_mem.1, h.δ.pos], by karith [h.peak_mem.2, h.δ_small]⟩

theorem spot (hz : z ∈ a.postbox) (low : a.δ ≤ a.D z.1.c) {θ ψ : K}
    (angle : Small (a.D z.1.c * a.d 639) ((θ, ψ)-z.1.ang)) :
    Small (a.D z.1.c * a.d 639) (z - (z.1.atAng θ ψ, 0)) := by
  have n := Small.disc hz.2
  have k : mon a.crate ≤ a.δ * a.d 639 := by
    kgrow [h.δ.low, h.δ.pos, (h.dp 639).low, (h.dp 639).pos, h.ladder]
  have t := k.trans (mul_le_mul_of_nonneg_right low (h.dp 639).pos.le)
  have e (x : K) : Small (a.D z.1.c * a.d 639) (x-x) := by
    rw [sub_self]
    exact Small.zero _ (mul_nonneg (h.δ.pos.le.trans low) (h.dp _).pos.le)
  exact ((e z.1.c).pair ((e z.1.v).pair (angle.symm.pair (e z.1.t)))).pair (n.mono t)

theorem cap_out (hz : z ∈ a.postbox) (low : a.δ ≤ a.D z.1.c) :
    ∃ y ∈ a.postbox, y.1.c = a.peak + a.δ ∧ Small (2 * a.D z.1.c) (z-y) := by
  refine ⟨(z.1.atC (a.peak+a.δ), z.2), ⟨h.cap_core, hz.2⟩, rfl, ?_⟩
  have p := h.δ.pos
  have d : 0 ≤ 2 * a.D z.1.c := by karith [p, low]
  have k : |z.1.c - (a.peak+a.δ)| ≤ 2 * a.D z.1.c := by
    unfold D at *
    exact abs_le.mpr ⟨by karith [p, low], by karith [p, low]⟩
  exact ((Small.k k).pair (show Small _ (z.1.2-z.1.2) by rw [sub_self]; exact .zero _ d)).pair
    (show Small _ (z.2-z.2) by rw [sub_self]; exact .zero _ d)

variable {patch r h' : Note}
    (rel : a.Release patch (a.graph H) C r h')
include rel

omit [GenericTheory] in
theorem cap_still (hy : y ∈ a.postbox) (e : y.1.c = a.peak + a.δ) :
    C.source y = y := by
  have n (x) (k : x ∈ disc a.mist y.1) : C (x + 0) = (0 : Gauge) x := by
    rw [add_zero]
    have l : a.D x.c ≤ -(0.001 * a.δ) := by
      have w := abs_le.mp (h.mist_small (x := y.1.c) (y := x.c) (mem_disc.mp k).fst)
      unfold D
      karith [w, e, h.δ.pos]
    exact (rel.top _ (a.buffer_core.slab hy.1 k) l).1
  have f := (Gauge.shift' 0 C y 0 rfl n).2.1
  rw [Gauge.zero_source, add_zero] at f
  exact f

end Valid

namespace Rigged
variable [ArcTheory] [IntegrationTheory]
variable (g : a.Rigged C) {patch r h' : Note}
    (rel : a.Release patch (a.graph H) C r h')
include g rel

theorem approach (hz : z ∈ a.postbox) (low : a.δ ≤ a.D z.1.c) :
    Small (a.D z.1.c * a.d 639) (C.source z - z) := by
  obtain ⟨y, hy, e, k⟩ := g.h.cap_out hz low
  have d := g.precise z hz y hy
  dsimp only at d
  rw [g.h.cap_still rel hy e, sub_self, sub_zero] at d
  have l : 2 * (1e6 * a.d 640) ≤ a.d 639 := by
    rw [g.h.d_eq, g.h.d_eq]
    ksolve (dial := g.h.small) []
  exact d.trans ((mul_le_mul_of_nonneg_left k (by karith [(g.h.dp 640).pos])).trans
    (by karith [(g.h.δ.pos.le.trans low) * l]))

end Rigged

omit [GenericTheory] [Morn] [Shed] [AlmanacTables] in
theorem look_eq (a : Wave) (z : Cylinder K) :
    a.look z = Function.update (a.polar z).pt.1 2 (((a.polar z).pt.1 2 - 3)/a.p.s) := by
  refine funext (Layout.four ?_ rfl ?_ rfl)
  · exact add_sub_cancel_right z.1.t (a.shift z.1.v)
  · rw [Function.update_self]
    rfl

namespace Valid
variable [ArcTheory] [IntegrationTheory] [TrackTheory] (h : a.Valid)
include h

theorem polar_lip (hz : z ∈ a.tube) (hy : y ∈ a.tube) (hv : z.1.v = y.1.v) :
    size (a.polar z - a.polar y) ≤ 1e11 * size (z-y) := by
  have t := h.steps.unit_lip z hz y hy
  have k := h.opening.lip y.1.v _ (h.steps.unit_in hz).dock _ (h.steps.unit_in hy).dock
  rw [a.polar_eq, a.polar_eq, hv, ← correct_eq, ← correct_eq, add_sub_add_comm]
  exact (Small.add t k).trans (by karith [t, Cart.size_nonneg (z-y)])

theorem look_close (hz : z ∈ a.tube) (hy : y ∈ a.tube) (hv : z.1.v = y.1.v)
    {d : K} (hd : 0 ≤ d)
    (k : Small (d * a.d 639 + d * a.d 639) (z-y)) :
    Small (d * a.d 610) (a.look z - a.look y) := by
  have s : 2e11 * a.d 639 ≤ a.d 610 * a.p.s := by
    rw [h.d_eq, h.d_eq, h.s_eq]
    ksolve (dial := h.small) []
  have f : Small (d * a.d 610 * a.p.s) (a.polar z - a.polar y) :=
    (h.polar_lip hz hy hv).trans (by unfold Small at k; karith [k, hd*s])
  have g := f.mono (mul_le_of_le_one_right (mul_nonneg hd (h.dp 610).pos.le) h.steps.unit)
  rw [look_eq, look_eq]
  refine Small.pi (Layout.four g.fst (g.snd.fst.app 0) ?_ (g.snd.fst.app 2))
  apply Small.k
  rw [Pi.sub_apply, Function.update_self, Function.update_self, ← sub_div, sub_sub_sub_cancel_right,
    abs_div, abs_of_pos h.ps.pos, div_le_iff₀ h.ps.pos]
  exact (f.snd.fst.app 1).abs

end Valid
end

namespace Rigged
variable [ArcTheory] [IntegrationTheory] [TrackTheory]
    (g : a.Rigged C) {patch r h' : Note} {b : Vane} {m : a.Move}
include g

theorem awash (rel : a.Release patch (a.graph H) C r h') (usePatch : a.Used patch)
    (vista : a.Vista b m) (fr : a.Frame j) (hz : z ∈ a.postbox) (n : h' z.1 ≠ 0)
    (i : K) :
    ∃ u, AxK.polar u = (a.deliver C z i).1 ∧
      b.Awash z.1.v (Function.update u 2 ((u 2 - 3)/j.s)) := by
  obtain ⟨k, θ, ψ, p, near⟩ := rel.eligible z.1 hz.1 n
  let x := z.1.atAng θ ψ
  have ray := g.h.anchor_tube (x := x) hz.1
  obtain ⟨lat, py, t⟩ := usePatch x k p
  have w := g.h.window
  have test := vista.clear z.1.v _ (a.look (C.source z))
    (w.lies _ ray) (w.I _ ray) (w.foot x)
  rw [w.c _ ray] at test
  have low : 51.99 * a.δ ≤ a.D z.1.c := by karith [g.h.force_D k, g.h.δ.pos]
  refine ⟨_, rfl, ?_⟩
  rw [fr.s, ← look_eq]
  refine test (le_trans (by karith) (g.h.core_mem hz.1).1) low ?_
    (by rw [← inv_pow]; exact lat) py (fun u l => t l u)
  have l : a.δ ≤ a.D z.1.c := by karith [low, g.h.δ.pos]
  have d := (g.approach rel hz l).add (g.h.spot hz l near)
  rw [sub_add_sub_cancel] at d
  exact g.h.look_close (g.tube hz) ray rfl (g.h.δ.pos.le.trans l) d

end Rigged

/-! Cancellation by the imprint value -/

namespace Rigged
open Slice Filter
variable [ArcTheory] (g : a.Rigged C)
include g

theorem cut_hol (b : a.Backing H) (hx : x ∈ slab a.core) :
    HolAt (Slice.cut x (C.push (a.graph H))) 0 := by
  have z := postbox_zero hx
  have F := ((g.h.hol_backing b (g.tube z)).at_disc mem_disc_self).comp
    ((g.hol z).at_disc mem_disc_self)
  have S := (Paid.hol g.scale (g.h.buffer g.h.packing.1) z).at_disc mem_disc_self
  have d : HolAt (fun n : NK => C.diff (x, n) Label.dt) 0 := by
    have u : HolAt (fun n : NK => C.u (x, n)) 0 :=
      (HolAt.fst .id).sub (.const (C.d x))
    exact ((HolAt.const (difZ C x Label.dt).1).add
      ((HolAt.const (difZ C x Label.dt).2.1).mul u)).add
      ((HolAt.const (difZ C x Label.dt).2.2).mul (HolAt.snd .id))
  have p := (S.mul F).comp (f := fun n => (x, n)) (.pair (.const x) .id)
  exact d.add p

theorem cancel {G : Plate.Family K} {patch r h' : Note}
    (b : a.Backing H) (rel : a.Release patch (a.graph H) C r h')
    (hx : x ∈ slab a.core)
    (pay : ∀ᶠ n in nhdsZ (0 : NK), G x.v (a.imprint C (x, n)) = -h' x / C.scale (x, n)) :
    (C.push (a.graph (H+G))).jet x = (a.tune x + r x, 0) ∧
    tame (C.push (a.graph (H+G))) (0.5 * a.y.X⁻¹) x := by
  obtain ⟨j, k⟩ := Slice.shift (g.cut_hol b hx) (-h' x)
    (g := Slice.cut x (C.push (a.graph (H+G)))) (by
      filter_upwards [pay, disc_mem_nhdsZ a.crate] with n p hn
      change C.diff _ _ + C.scale (x, n) *
        (H x.v _ + G x.v (a.imprint C (x, n)) - _) =
        C.diff _ _ + C.scale (x, n) * (H x.v _ - _) + _
      have z := (g.scale_exact (z := (x, n)) ⟨hx, hn⟩).low
      rw [add_sub_right_comm, p, mul_add, mul_div_cancel₀ _ z.ne_zero, ← add_assoc])
  rw [jet_cut, jet_cut, rel.jet _ hx] at j
  rw [hess_cut, hess_cut] at k
  refine ⟨j.trans (Prod.ext (add_neg_cancel_right ..) rfl), ?_⟩
  rw [tame, k]
  exact rel.tame _ hx

end Rigged

end Wave

/-!
## Delivery of fields

Send a scalar expression on the postbox through the footprint,
with a homogeneous factor. For nonzero weights we ask support in
a fixed narrower box (inclination and normal variables). This
facilitates **lifting** the delivery as required of a joint
field: without claiming any global lift of the address (or deciding
its domain), we'll recover values by a maximum formula, using arc
regularity to start.

All we use of this particular box is that it is nonempty,
compact and lies in the postbox in the indicated variables.
-/

/-- Variable part of a return address. -/
abbrev StampSlot := K × NK × NK

/-- Fill in a return address. -/
def address (v t : K) (q : StampSlot) : Cylinder K :=
  ((q.1, v, q.2.1, t), q.2.2)

omit [Request] [Design] [Forecast] in
theorem roll_in (θ : K) :
    ∃ k : K, IntK (k / (2*K.pi)) ∧ θ+k ∈ Icc 0 10 := by
  obtain ⟨z, j, l, r⟩ := IntK.exists_floor (θ / (2*K.pi))
  have p : 0 < 2*K.pi := by karith [TS.pi_bounds.1]
  rw [le_div_iff₀ p] at l
  rw [div_lt_iff₀ p] at r
  refine ⟨-z * (2*K.pi), ?_, by karith [l], by karith [r, TS.pi_bounds.2]⟩
  rw [mul_div_cancel_right₀ _ p.ne']
  exact j.neg

namespace Wave

variable {a : Wave} {z : Cylinder K}

def stampBand (a : Wave) := Icc (0.094 - a.y.X⁻¹) (0.2409 + a.y.X⁻¹)
def stampStrip (a : Wave) := Icc (-mon (a.w 100)) (mon (a.w 100))
def stampFace (a : Wave) := a.stampStrip ×ˢ a.stampStrip

def stampBox (a : Wave) : Set StampSlot :=
  a.stampBand ×ˢ (Icc 0 10 ×ˢ Icc 0 10) ×ˢ a.stampFace

theorem stamp_deck (bc : z.1.c ∈ a.stampBand) (face : z.2 ∈ a.stampFace) :
    ∃ k, DeckLabel k ∧ ∃ s ∈ a.stampBox, address z.1.v z.1.t s = byLabel k z := by
  obtain ⟨u, i, hu⟩ := roll_in z.1.θ
  obtain ⟨v, j, hv⟩ := roll_in z.1.ψ
  exact ⟨(0, 0, (u, v), 0), ⟨rfl, rfl, rfl, i, j⟩,
    (z.1.c, (z.1.θ+u, z.1.ψ+v), z.2), ⟨bc, ⟨hu, hv⟩, face⟩,
    Eq.symm (Prod.ext (Prod.ext (add_zero _) (Prod.ext (add_zero _) (Prod.ext rfl (add_zero _)))) rfl)⟩

theorem stamp_compact [GenericTheory] [IntegrationTheory] (a : Wave) : CompactZ a.stampBox := by
  have k {u v : K} : CompactZ (Icc u v) := by
    by_cases h : u ≤ v
    · rw [← uIcc_of_le h, ← boxZ_set_k]
      exact MeasureZ.compact_set _
    · rw [Icc_eq_empty h]
      exact .empty
  exact .prod k (.prod (.prod k k) (.prod k k))

theorem stamp_postbox {s} (k : s ∈ a.stampBox) (v t) :
    address v t s ∈ a.postbox := by
  have g (x) (h : x ∈ a.stampStrip) : High a.crate x :=
    ((Price.mon _).of_abs_le ((abs_le.mpr h).trans (le_abs_self _))).high (by eprice [a.y.pos])
  refine ⟨a.subset_pad _ k.1, ?_⟩
  rw [mem_disc, sub_zero]
  exact (g _ k.2.2.1).pair (g _ k.2.2.2)

variable [Block] [Bell] [AlmanacTables]
variable [Morn] [Shed] [Legacy]

theorem Valid.stamp_nonempty (h : a.Valid) : a.stampBox.Nonempty := by
  have x := h.X.pos
  have k : (0 : K) ∈ Icc 0 10 := ⟨le_rfl, by karith⟩
  have m := mon_pos (a.w 100)
  have s : (0 : K) ∈ a.stampStrip := ⟨neg_nonpos.mpr m.le, m.le⟩
  exact ⟨(0.2, (0, 0), (0, 0)), (show 0.2 ∈ a.stampBand from
    ⟨by karith [x], by karith [x]⟩), ⟨k, k⟩, s, s⟩

/-- A field ready for delivery of homogeneous degree chosen later. -/
structure Loaded (a : Wave) (C : Gauge) (f : Graph) (e : ℝ) : Prop where
  rig : a.Rigged C
  paid : Paid a.returnFee a.postbox f
  price (z : Cylinder K) : z ∈ a.postbox → Price e (f z)
  nonneg : 0 ≤ e
  stamp (z : Cylinder K) : z ∈ a.postbox → f z ≠ 0 →
    z.1.c ∈ a.stampBand ∧ z.2 ∈ a.stampFace
  loop (z : Cylinder K) : z ∈ a.postbox → ∀ k, a.Loop k → f (byLabel k z) = f z
  axis (z : Cylinder K) : z ∈ a.postbox → z.1.c ∈ a.axis → ∀ φ, f (byLabel (yaw φ) z) = f z

/-- Delivered inside the footprint, zero elsewhere. -/
structure Delivered (a : Wave) (C : Gauge) (f : Graph) (e : ℝ) (n : ℕ)
    (G : Plate.Family K) : Prop extends a.Loaded C f e where
  here (z : Cylinder K) : z ∈ a.postbox → ∀ i, 0 < i → G z.1.v (a.deliver C z i) = i ^ n * f z
  there (v p) : G v p ≠ 0 →
    ∃ z ∈ a.postbox, z.1.v = v ∧ ∃ i, 0 < i ∧ a.deliver C z i = p

variable {C : Gauge} {f : Graph} {e : ℝ}

theorem Loaded.send [WindowTheory] [GenericTheory] [ArcTheory] [IntegrationTheory]
    [TrackTheory] [CartTheory] [CartMore]
    (h : a.Loaded C f e) (n : ℕ) : ∃ G, a.Delivered C f e n G := by
  let S v p := ∃ z ∈ a.postbox, z.1.v = v ∧ ∃ i, 0 < i ∧ a.deliver C z i = p
  have k v p : ∃ r : K, (r ≠ 0 → S v p) ∧
      ∀ z ∈ a.postbox, z.1.v = v → ∀ i, 0 < i → a.deliver C z i = p → r = i ^ n * f z := by
    by_cases s : S v p
    · obtain ⟨y, hy, rfl, j, hj, rfl⟩ := s
      refine ⟨j^n * f y, fun _ => ⟨y, hy, rfl, j, hj, rfl⟩, fun z hz hv i hi hp => ?_⟩
      obtain ⟨rfl, d, hd, rfl⟩ := h.rig.fiber hz hy hv hi hj hp
      rw [h.loop _ hy _ (loop_deck _ hd)]
    · exact ⟨0, fun g => (g rfl).elim, fun z hz hv i hi hp => (s ⟨z, hz, hv, i, hi, hp⟩).elim⟩
  choose G g using k
  exact ⟨G, h, fun z hz i hi => (g _ _).2 z hz rfl i hi rfl,
    fun v p => (g v p).1⟩

namespace Delivered
variable {n : ℕ} {G : Plate.Family K}
    (d : a.Delivered C f e n G)
include d

variable {p : Plate.Pt K} {v : K}

theorem live (h : G v p ≠ 0) :
    ∃ z ∈ a.postbox, f z ≠ 0 ∧ z.1.v = v ∧ ∃ i, 0 < i ∧ a.deliver C z i = p := by
  obtain ⟨z, hz, rfl, i, hi, rfl⟩ := d.there _ _ h
  rw [d.here _ hz _ hi] at h
  exact ⟨_, hz, right_ne_zero_of_mul h, rfl, i, hi, rfl⟩

theorem zoom_pos (h : G v p ≠ 0) {r : K} (hr : 0 < r) :
    G v (Plate.zoom r p) = r^n * G v p := by
  obtain ⟨z, hz, rfl, i, hi, rfl⟩ := d.there _ _ h
  have k : Plate.zoom r (a.deliver C z i) = a.deliver C z (r*i) := (Plate.zoom_mul ..).symm
  rw [k, d.here _ hz _ (mul_pos hr hi), d.here _ hz _ hi, mul_pow, mul_assoc]

theorem zoom (v p) {r : K} (hr : 0 < r) :
    G v (Plate.zoom r p) = r^n * G v p := by
  by_cases h : G v (Plate.zoom r p) ≠ 0
  · have k := d.zoom_pos h (inv_pos.mpr hr)
    rw [Plate.zoom_inv hr.ne'] at k
    rw [k, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  by_cases g : G v p ≠ 0
  · exact d.zoom_pos g hr
  rw [not_ne_iff.mp h, not_ne_iff.mp g, mul_zero]

variable [GenericTheory] [WindowTheory]

theorem round_pos (h : G v p ≠ 0) {u t}
    (g : Round a.y.time.inherited a.y.time.slow u t) :
    G (v+u) (Plate.shift t p) = G v p := by
  obtain ⟨z, hz, rfl, i, hi, rfl⟩ := d.there _ _ h
  let k : Label K := (0, u, (0, 0), t)
  have hk : a.Loop k := ⟨rfl, FullTurn.zero, FullTurn.zero, g⟩
  have w := d.here _ (postbox_shift hz hk.c) _ hi
  rw [d.rig.deliver_loop hz _ hk, d.loop _ hz _ hk] at w
  exact w.trans (d.here _ hz _ hi).symm

theorem round {u t} (g : Round a.y.time.inherited a.y.time.slow u t) (v p) :
    G (v+u) (Plate.shift t p) = G v p := by
  by_cases h : G (v+u) (Plate.shift t p) ≠ 0
  · have k := d.round_pos h g.neg
    rw [add_neg_cancel_right, ← Plate.shift_add, neg_add_cancel, Plate.shift_zero] at k
    exact k.symm
  by_cases f : G v p ≠ 0
  · exact d.round_pos f g
  rw [not_ne_iff.mp h, not_ne_iff.mp f]

theorem axial (hz : z ∈ a.postbox) (ax : z.1.c ∈ a.axis) {i : K} (hi : 0 < i) :
    Plate.AxialAt (G z.1.v) (a.deliver C z i) := by
  intro φ
  have w := d.here (byLabel (yaw φ) z) (postbox_shift hz rfl) _ hi
  have k : (byLabel (yaw φ) z).1.v = z.1.v := add_zero _
  rw [k, d.rig.deliver_yaw hz _ ax, d.axis _ hz ax] at w
  exact w.trans (d.here _ hz _ hi).symm

variable {j : Hall K}

theorem axial_pos (fr : a.Frame j) (h : G v p ≠ 0) (lo : j.R p.1 ≤ 0.1035) :
    Plate.AxialAt (G v) p := by
  obtain ⟨z, hz, rfl, i, hi, rfl⟩ := d.there _ _ h
  have k : z.1.c ≤ 0.105 := by karith [abs_le.mp (d.rig.radius hz fr i), lo]
  exact d.axial hz (d.rig.h.mem_axis k) hi

theorem axial_low [AxK.Theory] (fr : a.Frame j) (lo : j.R p.1 ≤ 0.1035) :
    Plate.AxialAt (G v) p := by
  intro φ
  by_cases h : G v (Plate.rot φ p) ≠ 0
  · have l : j.R (Plate.rot φ p).1 = j.R p.1 := by
      change (AxK.srad (AxK.rot φ p.1) - 3) / j.s = _
      rw [AxK.srad_rot]; rfl
    have k := d.axial_pos fr h (l.trans_le lo) (-φ)
    rw [← Plate.rot_add, neg_add_cancel, Plate.rot_zero] at k
    exact k.symm
  by_cases f : G v p ≠ 0
  · exact d.axial_pos fr f lo φ
  rw [not_ne_iff.mp h, not_ne_iff.mp f]

end Delivered

/-! Joint width on band -/

variable [GenericTheory] [WindowTheory]

def bill (a : Wave) (C : Gauge) (p : Plate.Pt K) (z : Cylinder K) :=
  Plate.len p / Plate.len (a.imprint C z)

namespace Rigged
variable (g : a.Rigged C) {p : Plate.Pt K}
include g

theorem bill_pos (hp : p ∈ Plate.band) (hz : z ∈ a.postbox) :
    0 < a.bill C p z :=
  div_pos (Plate.len_pos (Plate.ne_zero_of_mem_band hp))
    (Plate.len_pos (Plate.ne_zero_of_mem_band (g.imprint_band hz)))

theorem bill_price (hp : p ∈ Plate.band) (hz : z ∈ a.postbox) :
    ExactPrice 0 (a.bill C p z) := by
  have h := (Plate.exactPrice_len hp).div (Plate.exactPrice_len (g.imprint_band hz))
  rwa [sub_self] at h

theorem bill_deliver (hz : z ∈ a.postbox) {i : K} (hi : 0 < i) :
    a.bill C (a.deliver C z i) z = i := by
  rw [bill, deliver, Plate.len_zoom _ hi.le, mul_div_cancel_right₀]
  exact (Plate.len_pos (Plate.ne_zero_of_mem_band (g.imprint_band hz))).ne'

theorem weight (hz : z ∈ a.postbox) {i : K} (hi : 0 < i)
    (hp : a.deliver C z i ∈ Plate.band) : ExactPrice 0 i := by
  have k := g.bill_price hp hz
  rwa [g.bill_deliver hz hi] at k

theorem sent (hz : z ∈ a.postbox) {i : K} (hi : ExactPrice 0 i) : a.deliver C z i ∈ Plate.band := by
  have k := hi.smul (g.imprint_band hz)
  rwa [zero_add] at k

end Rigged

namespace Delivered
variable {n : ℕ} {G : Plate.Family K} (d : a.Delivered C f e n G)
include d

theorem paid_band (v p) (hp : p ∈ Plate.band) : Price e (G v p) := by
  by_cases h : G v p = 0
  · rw [h]; exact Price.zero
  obtain ⟨z, hz, rfl, i, hi, rfl⟩ := d.there _ _ h
  have k := ((d.rig.weight hz hi hp).price.pow n).mul (d.price z hz)
  rw [d.here _ hz _ hi]
  simpa using k

variable [ArcTheory] [IntegrationTheory] [TrackTheory] [CartTheory] [CartMore]

omit [WindowTheory] in
theorem hol_arrival (hz : z ∈ a.postbox) {i : K} (hi : 0 < i) (ei : ExactPrice 0 i) :
    Hol (Function.uncurry G) (disc a.returnFee (z.1.v, a.deliver C z i)) := by
  intro u hu m
  obtain ⟨y, j, hy, hj, p, q⟩ := d.rig.deliver_arc hz hi ei hu.fst hu.snd
    (fun _ ht => (mem_disc.mp (m ht)).fst)
    (fun _ ht => (mem_disc.mp (m ht)).snd)
  have b := d.rig.h.buffer d.rig.h.crate.2
  refine ((hj.pow n).mul (Paid.hol d.paid b hz hy p)).congr fun t ht => ?_
  obtain ⟨w, v, g⟩ := q t ht
  exact ((d.here _ (b hz (p ht)) _ w).symm.trans (congrArg₂ G v g))

theorem hol (u : K × Plate.Pt K) (hu : u.2 ∈ Plate.band) :
    Hol (Function.uncurry G) (disc a.returnFee u) := by
  by_cases h : ∀ y ∈ disc a.returnFee u, G y.1 y.2 = 0
  · exact (Hol.const 0).congr (fun y hy => (h y hy).symm)
  push Not at h
  obtain ⟨⟨v, p⟩, k, q⟩ := h
  obtain ⟨z, hz, g, i, hi, r⟩ := d.there v p q
  subst v p
  have ei := d.rig.weight hz hi
    (Plate.disc_subset_band hu (by eprice [a.y.pos]) (mem_disc.mp k).snd)
  rw [← disc_eq k]
  exact d.hol_arrival hz hi ei

theorem lip :
    SizeLip (mon (e - a.returnFee - 1)) (Function.uncurry G) Plate.familyBand := by
  have k : PriceLip (e - a.returnFee) (Function.uncurry G) Plate.familyBand := by
    intro x hx y hy q h
    rcases le_or_gt q a.returnFee with l | r
    · exact ((d.paid_band x.1 x.2 hx).sub (d.paid_band y.1 y.2 hy)).mono (by linarith only [l])
    · have w := (d.hol y hy).price_sub_disc
        (fun _ hz => d.paid_band _ _
          (Plate.disc_subset_band hy (by eprice [a.y.pos]) (mem_disc.mp hz).snd))
        (h.high r) mem_disc_self h
      exact w.mono (by linarith only)
  exact k.sizeLip (sub_lt_self _ one_pos) (mon_pos _).le (ExactPrice.mon _).low

end Delivered
end Wave

/-!
## The maximum formula

A scalar Lipschitz function is to be recovered at `x`. Depending
on `x`, we can test a compact family of sample points, with
known values. If nonzero at `x`, it is itself sampled there.

Use the maximum formula for the positive and negative parts. This
allows a lift without producing a selector.
-/

namespace Sampling
omit [Request] [Design] [Forecast]
variable {A R B S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [Reps B S] [GenericTheory]
variable {s : Set A} {t : Set B} {p : A × B → A} {L : K}
    (ct : CompactZ t) (nt : t.Nonempty)
    (hl : LiftsOn p (s ×ˢ t)) (hm : MapsTo p (s ×ˢ t) s)
include ct nt hl hm

theorem part {f : A → K} (h : SizeLip L f s)
    (v : LiftsOn (fun u => f (p u)) (s ×ˢ t))
    (self : ∀ x ∈ s, f x ≠ 0 → ∃ y ∈ t, p (x, y) = x) :
    LiftsOn (fun x => max (f x) 0) s := by
  let q x y := max (f (p (x, y)) - L * size (p (x, y)-x)) 0
  have k : LiftsOn (Function.uncurry q) (s ×ˢ t) :=
    (v.sub ((LiftsOn.const L).mul
      ((hl.sub (.fst .id)).post Cart.lifts_size))).max (.const 0)
  refine LiftsOn.maxOn k ct fun x hx => ?_
  have u y (hy : y ∈ t) : q x y ≤ max (f x) 0 := by
    have g := h (p (x, y)) (hm ⟨hx, hy⟩) x hx
    rw [Cart.size_k] at g
    exact max_le_max (by karith [(abs_le.mp g).2]) le_rfl
  refine ⟨?_, ?_⟩
  · by_cases e : f x = 0
    · obtain ⟨y, hy⟩ := nt
      refine ⟨y, hy, (u y hy).antisymm ?_⟩
      rw [e, max_self]
      exact le_max_right _ _
    obtain ⟨y, hy, r⟩ := self x hx e
    exact ⟨y, hy, by unfold q; rw [r, sub_self, Cart.size_zero, mul_zero, sub_zero]⟩
  · rintro _ ⟨y, hy, rfl⟩; exact u y hy

theorem lift {f : A → K} (h : SizeLip L f s)
    (v : LiftsOn (fun u => f (p u)) (s ×ˢ t))
    (self : ∀ x ∈ s, f x ≠ 0 → ∃ y ∈ t, p (x, y) = x) :
    LiftsOn f s := by
  have g : SizeLip L (fun x => -f x) s := by
    intro x hx y hy
    dsimp only
    rw [neg_sub_neg, ← neg_sub (f x), Cart.size_neg]
    exact h x hx y hy
  refine ((part ct nt hl hm h v self).sub (part ct nt hl hm g v.neg
    (fun x hx k => self x hx (neg_ne_zero.mp k)))).congr ?_
  intro x _
  exact posPart_sub_negPart (f x)

end Sampling

namespace Wave
open Plate
variable [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

abbrev SurveySlot := (K × Pt K) × StampSlot

def surveyBox (a : Wave) : Set SurveySlot := familyBand ×ˢ a.stampBox

def addr (u : SurveySlot) := address u.1.1 (u.1.2.1 0) u.2

variable {a : Wave}

omit [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem addr_maps : MapsTo addr a.surveyBox a.postbox :=
  fun _ hu => stamp_postbox hu.2 _ _

omit [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem addr_lifts : LiftsOn addr a.surveyBox :=
  .pair (.pair (.fst (.snd .id))
    (.pair (.fst (.fst .id))
      (.pair (.fst (.snd (.snd .id))) (LiftsOn.apply (.fst (.snd (.fst .id))) _)))) (.snd (.snd (.snd .id)))

def atLength (a : Wave) (C : Gauge) (u : SurveySlot) := a.bill C u.1.2 (addr u)

def survey (a : Wave) (C : Gauge) (u : SurveySlot) :=
  (u.1.1, a.deliver C (addr u) (a.atLength C u))

variable {C : Gauge} [GenericTheory] [WindowTheory]

namespace Rigged
variable (g : a.Rigged C)
include g

theorem length_lifts : LiftsOn (a.atLength C) a.surveyBox :=
  ((lifts_len band).comp (.snd (.fst .id)) (fun _ hu => hu.1)).div
    ((lifts_len band).comp (g.imprint_lifts.comp addr_lifts addr_maps)
      (fun _ hu => g.imprint_band (addr_maps hu)))
    (fun _ hu => (len_pos (ne_zero_of_mem_band (g.imprint_band (addr_maps hu)))).ne')

theorem survey_lifts : LiftsOn (a.survey C) a.surveyBox :=
  let w := g.imprint_lifts.comp addr_lifts addr_maps
  .pair (.fst (.fst .id)) (.pair w.fst (g.length_lifts.smul w.snd))

theorem survey_maps : MapsTo (a.survey C) a.surveyBox familyBand :=
  fun _ hu => g.sent (addr_maps hu) (g.bill_price hu.1 (addr_maps hu))

end Rigged

omit [GenericTheory] [WindowTheory] [Morn] [Shed] [AlmanacTables] in
theorem arrival_time [AxK.Theory] (z) (i) : (a.deliver C z i).1 0 = z.1.t :=
  AxK.polar_zero (a.polar (C.source z)).pt.1

namespace Delivered
variable {f : Graph} {e : ℝ} {n : ℕ} {G : Family K}
    (d : a.Delivered C f e n G)
include d

theorem values_lifts :
    LiftsOn (fun u => Function.uncurry G (a.survey C u)) a.surveyBox :=
  ((d.rig.length_lifts.pow n).mul (d.paid.lifts.comp addr_lifts addr_maps)).congr
    (fun _ hu => (d.here _ (addr_maps hu) _ (d.rig.bill_pos hu.1 (addr_maps hu))).symm)

variable [AxK.Theory]

theorem survey_self (v p) (h : G v p ≠ 0) :
    ∃ s ∈ a.stampBox, a.survey C ((v, p), s) = (v, p) := by
  obtain ⟨z, hz, n, rfl, i, hi, rfl⟩ := d.live h
  obtain ⟨k, hk, s, hs, ad⟩ := stamp_deck (d.stamp z hz n).1 (d.stamp z hz n).2
  have ad' : addr ((z.1.v, a.deliver C z i), s) = byLabel k z := by
    change address z.1.v ((a.deliver C z i).1 0) s = _
    rw [arrival_time, ad]
  refine ⟨s, hs, Prod.ext rfl ?_⟩
  change a.deliver C _ (a.atLength C _) = _
  rw [atLength, ad', deliver, bill, d.rig.imprint_deck hz hk]
  change Plate.zoom (a.bill C (a.deliver C z i) z) (a.imprint C z) = _
  rw [d.rig.bill_deliver hz hi]
  rfl

variable [ArcTheory] [IntegrationTheory] [TrackTheory] [CartTheory] [CartMore]

theorem lifts : LiftsOn (Function.uncurry G) familyBand :=
  Sampling.lift (stamp_compact a) d.rig.h.stamp_nonempty d.rig.survey_lifts d.rig.survey_maps
    d.lip d.values_lifts (fun _ _ => d.survey_self _ _)

end Delivered
end Wave
/-!
## Two mailings

One deposit and one marker. Common cutoff stamp in inclination
and normal variables. On a smaller inclination interval it
is one sufficiently near the zero normal. Cutoff through a fee
rung, far enough up cost-wise that the mailings use only the
compact part of the postbox.
-/

namespace Wave

variable (a : Wave)

/-- Cutoff on an oriented distance (nonpositive gives zero). -/
def paste (x : K) := K.smoothTransition (x / mon (a.w 150))

def sheet (l u x : K) := a.paste (x-l) * a.paste (u-x)

def stripPaste := a.sheet (-mon (a.w 100)) (mon (a.w 100))

def paper (z : Cylinder K) :=
  a.sheet (0.094 - a.y.X⁻¹) (0.2409 + a.y.X⁻¹) z.1.c *
    a.stripPaste z.2.1 * a.stripPaste z.2.2

def tab (z : Cylinder K) := a.paste (0.105 + a.y.X⁻¹ - z.1.c)

theorem price_paste (x) : Price 0 (a.paste x) := Price.smoothTransition _

theorem price_sheet (l u x) : Price 0 (a.sheet l u x) :=
  ((a.price_paste _).mul (a.price_paste _)).mono (by simp)

theorem price_paper (z) : Price 0 (a.paper z) :=
  (((a.price_sheet _ _ _).mul (a.price_sheet _ _ _)).mul (a.price_sheet _ _ _)).mono (by simp)

section

theorem paste_lifts {q : Graph} (h : LiftsOn q a.postbox) :
    LiftsOn (fun z => a.paste (q z)) a.postbox :=
  (h.div (.const _) (fun _ _ => (mon_pos _).ne')).smoothTransition

theorem sheet_lifts {q : Graph} (h : LiftsOn q a.postbox) (l u) :
    LiftsOn (fun z => a.sheet l u (q z)) a.postbox :=
  (a.paste_lifts (h.sub (.const l))).mul (a.paste_lifts ((LiftsOn.const u).sub h))

variable [ElemTheory]

theorem paste_arc {f : K → K} (h : Arc f) (m : ∀ t ∈ delta, High a.returnFee (f t - f 0)) :
    Arc (fun t => a.paste (f t)) := by
  have k : Arc (fun t => f t / mon (a.w 150)) := by
    simp only [div_eq_mul_inv]; exact h.mul (.const _)
  refine k.smoothTransition (fun t ht => ?_)
  rw [← sub_div]
  exact ((m t ht).price.div (ExactPrice.mon _).low).mono (by eprice [a.y.pos])

theorem paste_flip {f : K → K} (h : Arc f) (m : ∀ t ∈ delta, High a.returnFee (f t - f 0))
    (u) : Arc (fun t => a.paste (u - f t)) :=
  a.paste_arc ((Arc.const u).sub h) (fun t ht => by
    rw [sub_sub_sub_cancel_left, ← neg_sub (f t)]
    exact (m t ht).neg)

theorem sheet_arc {f : K → K} (h : Arc f) (m : ∀ t ∈ delta, High a.returnFee (f t - f 0))
    (l u) : Arc (fun t => a.sheet l u (f t)) :=
  (a.paste_arc (h.sub (.const l))
    (fun t ht => by rw [sub_sub_sub_cancel_right]; exact m t ht)).mul (a.paste_flip h m u)

theorem paid_paper : Paid a.returnFee a.postbox a.paper where
  lifts := ((a.sheet_lifts (.fst (.fst .id)) _ _).mul
    (a.sheet_lifts (.fst (.snd .id)) _ _)).mul (a.sheet_lifts (.snd (.snd .id)) _ _)
  arc h :=
    let m t (ht : t ∈ delta) := mem_disc.mp (h.probe ht)
    ((a.sheet_arc h.arc.fst.fst (fun t ht => (m t ht).fst.fst) _ _).mul
      (a.sheet_arc h.arc.snd.fst (fun t ht => (m t ht).snd.fst) _ _)).mul
      (a.sheet_arc h.arc.snd.snd (fun t ht => (m t ht).snd.snd) _ _)
  eq h := h.rel.elim

theorem paid_tab : Paid a.returnFee a.postbox a.tab where
  lifts := a.paste_lifts (.sub (.const _) (.fst (.fst .id)))
  arc h := a.paste_flip h.arc.fst.fst (fun _ ht => (mem_disc.mp (h.probe ht)).fst.fst) _
  eq h := h.rel.elim

end

variable {a} {z : Cylinder K}

theorem paste_loc {x} (h : a.paste x ≠ 0) : 0 ≤ x :=
  le_of_not_gt (fun l => h (K.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg l.le (mon_pos _).le)))

theorem sheet_loc {l u x} (h : a.sheet l u x ≠ 0) : x ∈ Icc l u :=
  ⟨sub_nonneg.mp (paste_loc (left_ne_zero_of_mul h)),
   sub_nonneg.mp (paste_loc (right_ne_zero_of_mul h))⟩

theorem paper_loc (h : a.paper z ≠ 0) :
    z.1.c ∈ a.stampBand ∧ z.2 ∈ a.stampFace :=
  let l := left_ne_zero_of_mul h
  ⟨sheet_loc (left_ne_zero_of_mul l), sheet_loc (right_ne_zero_of_mul l),
    sheet_loc (right_ne_zero_of_mul h)⟩

theorem tab_loc (h : a.tab z ≠ 0) : z.1.c ∈ a.axis :=
  a.subset_pad _ (sub_nonneg.mp (paste_loc h))

theorem paste_one {x} (h : mon (a.w 150) ≤ x) : a.paste x = 1 :=
  K.smoothTransition.one_of_one_le ((one_le_div (mon_pos _)).mpr h)

theorem sheet_one {l u x} (h : mon (a.w 150) ≤ x-l) (g : mon (a.w 150) ≤ u-x) :
    a.sheet l u x = 1 := by rw [sheet, paste_one h, paste_one g, mul_one]

theorem strip_one {x} (h : High a.returnFee x) : a.stripPaste x = 1 := by
  apply sheet_one
  · kgrow [h, a.y.pos]
  · kgrow [h, a.y.pos]

variable [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

namespace Valid
variable (h : a.Valid)
include h

/-- Home leaves room for the cutoff. -/
theorem trim {x y} (g : y ∈ disc a.mist x) :
    |y-x| ≤ 0.1 * a.y.X⁻¹ ∧ mon (a.w 150) ≤ 0.1 * a.y.X⁻¹ := by
  constructor
  · kgrow [mem_disc.mp g, h.X.low, h.X.pos, a.y.pos]
  · kgrow [h.X.low, h.X.pos, a.y.pos]

theorem tab_one (hx : z.1.c ∈ a.iris) : a.tab z = 1 := by
  obtain ⟨x, u, t⟩ := hx
  change x ≤ _ at u
  exact paste_one (by karith [u, abs_le.mp (h.trim t).1, (h.trim t).2, h.X.pos])

theorem home_core : a.home ⊆ a.core := by
  rintro _ ⟨_, ⟨l, r⟩, t⟩
  exact ⟨_, ⟨by karith [l, h.X.pos], by karith [r, h.X.pos]⟩, t⟩

theorem paper_one (hx : z.1.c ∈ a.home) (m : High a.returnFee z.2) :
    a.paper z = 1 := by
  obtain ⟨x, ⟨l, r⟩, t⟩ := hx
  obtain ⟨g, s⟩ := h.trim t
  rw [paper, strip_one m.fst, strip_one m.snd, mul_one, mul_one]
  exact sheet_one (by karith [abs_le.mp g, s, l, h.X.pos]) (by karith [abs_le.mp g, s, r, h.X.pos])

end Valid

/-- Degree zero message for marking. -/
def mailMark (a : Wave) (z : Cylinder K) := a.paper z * a.tab z

/-- Degree one message for amending. -/
def mailPay (a : Wave) (C : Gauge) (h' : Note) (z : Cylinder K) :=
  a.paper z * (-h' z.1 / C.scale z)

omit [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem stamp_move (a : Wave) (z : Cylinder K) {k : Label K} (hc : k.c = 0) :
    a.paper (byLabel k z) = a.paper z ∧ a.tab (byLabel k z) = a.tab z := by
  have e : (byLabel k z).1.c = z.1.c := by change z.1.c + k.c = _; rw [hc, add_zero]
  rw [paper, tab, e]
  exact ⟨rfl, rfl⟩

variable {C : Gauge} {patch r h' : Note} {H : Plate.Family K}
variable [GenericTheory] [WindowTheory] [ArcTheory] [ElemTheory]

namespace Rigged
variable (g : a.Rigged C)
include g

omit [GenericTheory] [WindowTheory] [ArcTheory] in
theorem load_mark : a.Loaded C a.mailMark 0 where
  rig := g
  paid := a.paid_paper.mul a.paid_tab
  price z _ := ((a.price_paper z).mul (a.price_paste _)).mono (by simp)
  nonneg := le_rfl
  stamp _ _ h := paper_loc (left_ne_zero_of_mul h)
  loop z _ _ k :=
    let w := a.stamp_move z k.c
    congrArg₂ (· * ·) w.1 w.2
  axis z _ _ φ :=
    let w := a.stamp_move z (k := yaw φ) rfl
    congrArg₂ (· * ·) w.1 w.2

variable (rel : a.Release patch (a.graph H) C r h')
include rel

omit [WindowTheory] in
theorem load_pay : a.Loaded C (a.mailPay C h') (a.E/1e5) where
  rig := g
  paid := by
    have fst : Paid a.packing a.postbox (fun z => h' z.1) :=
      { lifts := rel.fee.lifts.comp (.fst .id) (fun _ hz => hz.1)
        arc := fun h => rel.fee.arc
          ⟨h.arc.fst, fun _ ht => (h.maps ht).1, fun _ ht => (mem_disc.mp (h.probe ht)).fst⟩
        eq := fun h => h.rel.elim }
    exact a.paid_paper.mul (Paid.weaken
      (fst.neg.div g.scale (fun _ => g.scale_exact)) g.h.packing.2)
  price z hz := ((a.price_paper z).mul
    ((rel.cost z.1 hz.1).neg.div (g.scale_exact hz).low)).mono (by simp)
  nonneg := by eprice [a.y.pos]
  stamp _ _ h := paper_loc (left_ne_zero_of_mul h)
  loop z hz k hk := by
    rw [mailPay, (a.stamp_move z hk.c).1, (g.source_loop hz hk).1,
      show h' (byLabel k z).1 = h' z.1 from rel.h_loop _ hz.1 _ hk]
    rfl
  axis z hz ax φ := by
    have e : h' (byLabel (yaw φ) z).1 = h' z.1 := by
      change h' (z.1 + _) = _
      rw [yaw_ang, rel.h_axis _ hz.1 ax]
    rw [mailPay, (a.stamp_move z (k := yaw φ) rfl).1, (g.source_yaw hz ax φ).1, e]
    rfl

end Rigged

variable [IntegrationTheory] [TrackTheory] [CartTheory] [CartMore] [AxK.Theory]
  [EngineTheory]

open Filter

/-- Send both messages and inspect the return. -/
theorem Valid.issue (h : a.Valid) {j} (fr : a.Frame j) (b : a.Backing H)
    {B m} (vista : a.Vista B m)
    (rel : a.Release patch (a.graph H) C r h') (U : a.Used patch)
    {A r₀} (clear : a.Clear A r₀ a.packing 0) (ahead : a.ahead A C)
    (aura : a.Aura H A) :
    ∃ G k, a.Return j H B C r G k := by
  have g := h.rigged (by karith [h.X.pos]) rel.toClear
  have aura := g.transfer (h.rigged le_rfl clear) ahead aura
  obtain ⟨M, N⟩ := g.load_mark.send 0
  obtain ⟨G, D⟩ := (g.load_pay rel).send 1
  have fee : a.y.x * c 99.99 = a.returnFee := by eprice [a.y.pos]
  have w (x) (hx : x ∈ slab a.home) :=
    g.cancel (G := G) b rel (x := x) (h.home_core hx) (by
      filter_upwards [disc_mem_nhdsZ a.returnFee] with n hn
      have hz : (x, n) ∈ a.postbox := ⟨h.home_core hx, disc_anti h.crate.2 hn⟩
      have high := mem_disc.mp hn
      rw [sub_zero] at high
      have p := D.here _ hz 1 one_pos
      rwa [deliver, Plate.zoom_one, mailPay, h.paper_one (z := (x, n)) hx high, pow_one, one_mul, one_mul] at p)
  refine ⟨G, fun p => 1 - M 0 p, fun x hx => (w x hx).1, fun x hx => (w x hx).2,
    ?_, ?_, ?_, ?_, ?_, ?_, D.paid_band, ?_, ?_, ?_⟩
  · intro x hx iris hv φ
    have hz : (x, (0 : NK)) ∈ a.postbox := postbox_zero (h.home_core hx)
    have t : a.tab (x, 0) = 1 := h.tab_one iris
    have l := tab_loc (t.trans_ne one_ne_zero)
    have k := (N.axial hz l one_pos φ).trans (N.here _ hz _ one_pos)
    rw [deliver, Plate.zoom_one, mailMark, t, h.paper_one (z := (x, 0)) hx High.zero, pow_zero, mul_one, mul_one] at k
    change M x.v _ = _ at k
    rw [hv] at k
    exact sub_eq_zero.mpr k.symm
  · rw [fee]
    refine ⟨by eprice [a.y.pos], ?_, ?_,
      (LiftsOn.const 1).sub (N.lifts.comp (.pair (.const 0) .id) (fun _ hp => hp)),
      fun _ hp => (Price.one.sub (N.paid_band 0 _ hp)).mono (by eprice [a.y.pos])⟩
    · intro z _ r hr
      dsimp only
      rw [N.zoom _ _ hr, pow_zero, one_mul]
    · intro p hp f F n
      exact (Arc.const 1).sub (N.hol (0, p) hp ((Arc.const 0).pair F)
        (fun _ ht => (mem_disc.mp mem_disc_self).pair (mem_disc.mp (n ht))))
  · intro t ht p _
    have k := N.round (h.next_round ht) 0 p
    rw [add_zero] at k
    exact congrArg (1 - ·) k
  · intro p _ n
    have k : M 0 p ≠ 0 := fun e => n (by rw [e, sub_zero])
    obtain ⟨z, hz, w, v, i, hi, rfl⟩ := N.live k
    have l := tab_loc (right_ne_zero_of_mul w)
    have u : z.1.c ≤ 0.105001 := h.axis_mem l
    have t := abs_le.mp (g.radius hz fr i)
    refine ⟨by karith [t, (h.core_mem hz.1).1], by karith [t, u], fun φ => ?_⟩
    rw [← v]
    exact congrArg₂ (· + ·) (g.axial b aura hz l hi z.1.v φ) (D.axial hz l hi φ)
  · exact fun _ _ _ => D.axial_low fr
  · rw [fee]
    refine ⟨by eprice [a.y.pos], ?_, D.hol, D.lifts, fun v _ hp =>
      (D.paid_band v _ hp).mono (by eprice [a.y.pos])⟩
    intro v p _ r hr
    rw [D.zoom v p hr, pow_one]
  · exact fun _ _ hv v p _ => D.round hv v p
  · intro _ _ _ n
    obtain ⟨z, hz, _, i, _, rfl⟩ := D.there _ _ n
    obtain ⟨l, r⟩ := h.core_mem hz.1
    have t := abs_le.mp (g.radius hz fr i)
    exact ⟨by karith [l, t], by karith [r, t]⟩
  · intro _ _ _ n
    obtain ⟨z, hz, w, rfl, i, _, rfl⟩ := D.live n
    exact g.awash rel U vista fr hz
      (fun e => w (by rw [mailPay, e, neg_zero, zero_div, mul_zero])) i

end Wave
end

open ZoomCalc Harbor

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Morn] [Shed] [Legacy]

theorem borderTheory [GenericTheory] [ElemTheory] [ArcTheory] [IntegrationTheory]
    [Silo.Warden.LowTheory] [CartTheory] [CartMore] [AxK.Theory]
    [TrackTheory] [WindowTheory] [EngineTheory] [Legacy.Begin] :
    BorderTheory where
  border _ _ _ h := h.border
  bridge _ _ _ _ _ h f b clear vista :=
    ⟨h.scan f b clear vista, h.capJet f b clear vista,
      fun rel U g => h.issue f b vista rel U g⟩
  free _ _ h := h.free_day

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.borderTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
