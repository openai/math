module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutRadar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorDFWaveEDEngine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# The mesh of testing domains

The rectangular probes and symmetry translations used in solving.
Allows optional extra tests in the parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Ext.D.F.ED

open ZoomCalc T.Glide Spool
open Set

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} {q z : Place} {w : GaugeWidth}

/-! ## Timing -/

theorem pos (c : Chance) : 0 < c.ω := by eprice [c.y.pos]

theorem big (c : Chance) : 1000 * c.ω ≤ brassFee c := by
  eprice [c.y.pos]

def radFee (c : Chance) := 0.6002 * c.ω

namespace Timing

theorem core {c : Chance} (v : c.Valid) :
    c.yCore ≤ 0.2048 * c.ω := by
  eprice [c.y.pos, v.room.2]

variable (v : f.c.Valid)
include v

theorem width_y {x} (bed : f.c.Bed x) :
    f.c.yWidth f.center x ≤ 0.2658 * f.c.ω := by
  have t := Chance.turn_bed (Kiosk.Middle.center f.toKiosk).bed bed
  eprice [f.c.y.pos, v.room.2, t]

theorem width (x : K) :
    f.c.normalWidth f.center w x ≤ radFee f.c :=
  le_trans (v.room.normal_le ..) (by unfold radFee; eprice [f.c.y.pos, v.room.2])

theorem disc_sub (bed : f.c.Bed q.2.1) :
    disc (radFee f.c) q ⊆ f.road.hood w q := by
  intro z (hz : High _ _)
  refine ⟨hz.fst.mono ?_, hz.snd.fst.mono (width v _), hz.snd.snd.mono
    ((width_y v bed).trans ?_)⟩ <;>
    change _ ≤ 0.6002 * f.c.ω <;> eprice [f.c.y.pos]

omit v in
theorem velocity {c : Chance} (v' : c.Valid) (i) :
    Price (-0.000001 * c.ω) (c.velocity i) := by
  have p := v'.unit_price.mul v'.red_exact.price
  rw [Chance.velocity_eq]
  have o : Price (-0.000001 * c.ω) (1 : K) := Price.one.mono (by eprice [c.y.pos])
  fin_cases i
  · exact ⟨⟨p.mono (by eprice [c.y.pos]), Price.zero⟩, .zero⟩
  · exact (Price.zero (A := Place))
  · exact ⟨Price.zero, o, Price.zero⟩
  · exact ⟨Price.zero, Price.zero, o⟩

theorem room (bed : f.c.Bed q.2.1) : Room f.c (f.road.hood w q) where
  pos := pos _
  wide := (WideZ.disc ..).prod ((WideZ.disc ..).prod (WideZ.disc ..))
  rise hz i t ht := by
    rw [← Road.hood_eq v.room hz]
    apply disc_sub v ((Road.hood_radial hz).bed v.room bed)
    rw [mem_disc, add_sub_cancel_left]
    exact (ht.smul_price (velocity v i)).mono (by unfold radFee; eprice [f.c.y.pos])

theorem time (hz : z ∈ f.road.hood w q)
    (t : K) (ht : High (0.001 * f.c.ω) t) :
    z + t • f.c.velocity 0 ∈ f.road.hood w q := by
  rw [← Road.hood_eq v.room hz]
  constructor
  · rw [mem_disc, Prod.fst_add, add_sub_cancel_left]
    exact (ht.smul_price (velocity v 0)).fst.mono (by eprice [f.c.y.pos])
  · rw [Chance.velocity_eq]
    simp

theorem angle (hz : z ∈ f.road.hood w q)
    (t : K) (ht : High (f.c.yWidth f.center q.2.1) t) :
    z + t • f.c.velocity 3 ∈ f.road.hood w q := by
  rw [← Road.hood_eq v.room hz, Chance.velocity_eq]
  simp [Road.hood, mem_disc, (Road.hood_radial hz).y_eq v.room]
  exact ht

omit v in
theorem brass : 1000 * f.c.ω ≤ brassFee f.c := big _

end Timing

/-! ## Patches of stable depth -/

def Zone (f : Gateway) (U : K → Prop) : Prop :=
  ∀ ⦃x y⦄, U x → f.c.Radial f.center .glow x y → U y

theorem Zone.hood {U} (s : Zone f U) (x : U q.2.1) (h : z ∈ f.road.hood w q) :
    U z.2.1 :=
  s x (Road.hood_radial (w := .glow) (r := f.road)
    (by cases w; exact Road.hood_anti h; exact h))

namespace Zone
open scoped DPrice

theorem all : Zone f (fun _ => True) := fun _ _ _ _ => trivial

theorem empty : Zone f (fun _ => False) := fun _ _ h => h.elim

theorem inter {U V} (u : Zone f U) (v : Zone f V) : Zone f (fun x => U x ∧ V x) :=
  fun _ _ h k => ⟨u h.1 k, v h.2 k⟩

theorem const (P : Prop) : Zone f (fun _ => P) := fun _ _ h _ => h

variable (v : f.c.Valid)
include v

theorem bed : Zone f f.c.Bed := fun _ _ h k => k.bed v.room h

theorem front : Zone f f.c.FrontRow := fun _ _ h k => k.front v.room h

theorem act : Zone f f.road.Act := by
  intro x y h k
  exact ⟨k.bed v.room h.1, k.range v.room h.2
    (by change Low _ (f.center / 2); unfold Kiosk.center; dprice f.c.y.pos [])⟩

theorem half (s) : Zone f (f.road.InHalf s) :=
  fun _ _ h k => Road.InHalf.move v.room k h

theorem quiet : Zone f f.road.Quiet :=
  fun _ _ h k => Road.Quiet.move v.room k h

theorem gap {x} (m : f.Middle x) : Zone f (f.c.Gap x) :=
  fun _ _ h k => k.gap_move v.room m.transverse h

theorem center : Zone f (f.c.Gap f.center) :=
  gap v (Kiosk.Middle.center _)

theorem outlet : Zone f (f.c.Gap f.road.outlet) :=
  gap v (Gateway.outlet_middle _)

theorem seals {x} (m : f.Middle x) : Zone f (f.c.Seal x) :=
  fun _ _ h k => k.seal_move v.room m.transverse h

theorem spot {x} (m : f.Middle x) :
    Zone f (fun y => Price f.c.glowWidth (y - x)) := by
  intro q z h k
  have r := v.room
  have t : f.Middle q := m.gap (h.mono r.gap_glow.le)
  have d : Price f.c.glowWidth (z - q) := by rw [← t.transverse.glow]; exact k
  exact d.sub_trans h

end Zone

def area (U : K → Prop) : Set Place := {q | U q.2.1}

theorem deck_neg {c : Chance} {y} (d : c.DeckY y) : c.DeckY (-y) := by
  obtain ⟨t, t0, rfl⟩ := d
  exact ⟨-t, by rw [Turn, neg_div]; exact IntK.neg t0, by rw [mul_neg]⟩

theorem deck_zero {c : Chance} : c.DeckY 0 :=
  ⟨0, by rw [Turn, zero_div]; exact IntK.zero, (mul_zero _).symm⟩

/-! ## The venue of a hard-label solve -/

structure Program (f : Gateway) (T : Type) where
  n : ℕ
  label : T → f.register.Label
  cap : n ≤ f.c.wall
  valid : f.c.Valid
  won : f.Won

structure Venue (f : Gateway) (T : Type) extends Program f T where
  /-- Extra support restriction. -/
  watch : T → K → Prop
  stable (t) : Zone f (watch t)
  /-- Where testing at (also) the glow width. -/
  flare : T → K → Prop
  /-- Where testing independence of the first Pair. -/
  still : T → K → Prop
  calm (t) : Zone f (still t)
  /-- Where testing joint liftability. -/
  scope : Set T
  /-- Additional arc tests. -/
  sound : (K → T) → Prop

variable {T : Type}

namespace Venue

variable (s : Venue f T)

structure Live (t : T) (q : Place) : Prop where
  bed : f.c.Bed q.2.1
  pays : f.road.LiveAt s.n (s.label t) q.1.1 q.2.1 q.2.2
  watch : s.watch t q.2.1

def Wants (t : T) (x : K) : GaugeWidth → Prop
  | .regular => True
  | .glow => s.flare t x

/-- Deck shift or (testing stationarity) first Pair alone.
The latter need *not* preserve Live. -/
def Move (t : T) (x : K) (u : Pair) (y : K) : Prop :=
  (f.c.Loop u ∧ f.c.DeckY y) ∨ (s.still t x ∧ y = 0)

inductive Curve : (K → T) → (K → Place) → Prop
  | probe {t q w a} :
      s.Live t q → s.Wants t q.2.1 w → Arc a →
      MapsTo a delta (f.road.hood w q) →
      Curve (fun _ => t) a
  | extra {p q} :
      s.sound p → (∀ r ∈ delta, s.Live (p r) q) →
      Curve p (fun _ => q)

variable {s} {t : T}

theorem Live.cell (h : s.Live t q) : Cell f.road (s.label t) q :=
  h.pays.mono (s.won.braided ..) le_rfl s.cap

theorem Live.move (h : s.Live t q) (hz : z ∈ f.road.hood w q) :
    s.Live t z :=
  ⟨(Zone.bed s.valid).hood h.bed hz,
   s.won.live_hood s.valid.room s.cap hz h.pays,
   (s.stable t).hood h.watch hz⟩

theorem live_iff (hz : z ∈ f.road.hood w q) :
    s.Live t q ↔ s.Live t z :=
  ⟨fun h => h.move hz, fun h => h.move (w := w)
    (by rw [Road.hood_eq s.valid.room hz]; exact Road.hood_self)⟩

theorem Move.deck {x u y} (h : s.Move t x u y) : f.c.DeckY y := by
  rcases h with h | ⟨-, rfl⟩
  · exact h.2
  · exact deck_zero

theorem Move.rev {x u y} (h : s.Move t x u y) :
    s.Move t (x + 0) (-u) (-y) := by
  rw [add_zero]
  exact h.imp (fun g => ⟨Round.neg g.1, deck_neg g.2⟩)
    (fun g => ⟨g.1, neg_eq_zero.mpr g.2⟩)

def mesh (s : Venue f T) : Mesh T Place where
  live := s.Live
  scope := s.scope
  curve := s.Curve
  mirror t z q := ∃ u y, s.Move t q.2.1 u y ∧ z = q + (u, 0, y)
  radius := radFee f.c
  visible h := by
    cases h with
    | probe h _ _ m => exact fun _ hr => h.move (m hr)
    | extra _ g => exact g
  slide {p a v} h hv := by
    have d (z) : z + v ∈ disc (radFee f.c) z := by rwa [mem_disc, add_sub_cancel_left]
    cases h with
    | probe h k a' m =>
      refine .probe h k (a'.add (.const v)) ?_
      intro r hr
      rw [← Road.hood_eq s.valid.room (m hr)]
      exact Timing.disc_sub s.valid (h.move (m hr)).bed (d _)
    | extra o k =>
      exact .extra o (fun r hr => (k r hr).move (w := .regular)
        (Timing.disc_sub s.valid (k r hr).bed (d _)))
  cover h _ a m :=
    .probe (w := .regular) h trivial a (m.mono_right (Timing.disc_sub s.valid h.bed))
  both {t q z v} h hv := by
    obtain ⟨u, y, mv, rfl⟩ := h
    refine ⟨u, y, mv.imp_right (fun g => ⟨s.calm t g.1 ?_, g.2⟩), add_right_comm ..⟩
    rw [Chance.Radial, Prod.snd_add, Prod.fst_add, add_sub_cancel_left]
    exact hv.snd.fst.price.mono (Timing.width s.valid _)

theorem Live.covers (h : s.Live t q) (k : s.Wants t q.2.1 w) :
    s.mesh.Covers t (f.road.hood w q) where
  live hz := h.move hz
  curve a m := Curve.probe h k a m

theorem Live.cover (h : s.Live t q) :
    s.mesh.Covers t (f.road.hood .regular q) :=
  h.covers trivial

theorem space (s : Venue f T) : Space f.c s.mesh :=
  fun _ _ (h : s.Live ..) => ⟨_, Road.hood_self, Timing.room s.valid h.bed, h.cover⟩

variable {R : Type} [Reps T R]
  {A B : Type} [Reps A B] [Arcs A]
  {g : T → Place → A}

/-- To verify symmetry, suffices from the nonzero side. -/
theorem lit [Zero A]
    (hol : ∀ ⦃t q⦄, s.Live t q → ∀ ⦃w⦄, s.Wants t q.2.1 w → Hol (g t) (f.road.hood w q))
    (extra : ∀ ⦃p q⦄, s.sound p → (∀ r ∈ delta, s.Live (p r) q) → Arc (fun r => g (p r) q))
    (lifts : LiftsOn (Function.uncurry g) (s.scope ×ˢ univ))
    (sym : ∀ ⦃t q u y⦄, s.Live t q → s.Move t q.2.1 u y → g t (q + (u, 0, y)) = g t q)
    (live : ∀ ⦃t q⦄, g t q ≠ 0 → s.Live t q) : s.mesh.Lit g where
  arc h := by
    cases h with
    | probe h k a m => exact hol h k a m
    | extra o k => exact extra o k
  lifts := lifts
  blank h := not_ne_iff.mp (fun a => h (live a))
  match_eq {t z q} e := by
    obtain ⟨u, y, mv, rfl⟩ := e
    by_cases a : g t q ≠ 0
    · exact sym (live a) mv
    by_cases b : g t (q + (u, 0, y)) ≠ 0
    · simpa [add_assoc, show ((0, 0, 0) : Place) = 0 from rfl] using (sym (live b) mv.rev).symm
    exact (not_ne_iff.mp b).trans (not_ne_iff.mp a).symm

theorem vis
    (hol : ∀ ⦃t q⦄, s.Live t q → Hol (g t) (f.road.hood .glow q))
    (extra : ∀ ⦃p q⦄, s.sound p → (∀ r ∈ delta, s.Live (p r) q) → Arc (fun r => g (p r) q))
    (lifts : LiftsOn (Function.uncurry g) s.mesh.patch)
    (sym : ∀ ⦃t q u y⦄, s.Live t q → f.c.DeckY y → g t (q + (u, 0, y)) = g t q) :
    s.mesh.Vis g where
  arc h := by
    cases h with
    | @probe _ _ w _ h _ a m =>
      refine hol h a ?_
      cases w
      · exact m.mono_right Road.hood_anti
      · exact m
    | extra o k => exact extra o k
  lifts := lifts
  match_eq e := by
    obtain ⟨⟨_, _, mv, rfl⟩, -, h⟩ := e
    exact sym h mv.deck

end Venue
end Ext.D.F.ED
end

section
namespace ZoomCalc.Mesh.Lit

open Ext Ext.D.F Ext.T.Glide Ext.D.F.Spool Ext.D.F.ED

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway} {q : Place}
variable {T R : Type} [Reps T R] {s : Venue f T} {t : T}
  {A B : Type} [Reps A B] [Arcs A] [Zero A] {g : T → Place → A}
variable (h : s.mesh.Lit g)
include h

theorem awake (a : g t q ≠ 0) : s.Live t q :=
  of_not_not fun k => a (h.blank k)

theorem move {u y} (a : s.Move t q.2.1 u y) : g t (q + (u, 0, y)) = g t q :=
  h.match_eq ⟨u, y, a, rfl⟩

theorem period {u y} (a : f.c.Loop u) (d : f.c.DeckY y) (z) : g t (z + (u, 0, y)) = g t z :=
  h.move (.inl ⟨a, d⟩)

theorem still {x} (a : s.still t x) (u v y) : g t (u, x, y) = g t (v, x, y) := by
  simpa using h.move (q := (v, x, y)) (t := t) (u := u - v) (.inr ⟨a, rfl⟩)

theorem hood {w} (a : s.Wants t q.2.1 w) : Hol (g t) (f.road.hood w q) := by
  by_cases k : s.Live t q
  · exact (k.covers a).hol h.vis
  · exact (Hol.const 0).congr fun _ hz => (h.blank (mt (Venue.live_iff hz).mpr k)).symm

theorem regular (t q) : Hol (g t) (f.road.hood .regular q) :=
  h.hood trivial

theorem glow (a : s.flare t q.2.1) : Hol (g t) (f.road.hood .glow q) :=
  h.hood a

theorem lane {w} (a : ∀ x, s.Wants t x w) : f.road.LaneAt s.n (s.label t) w (g t) where
  bed b := (h.awake b).bed
  live b := (h.awake b).pays
  hol _ := h.hood (a _)
  period := h.period

end ZoomCalc.Mesh.Lit
end

section
namespace Ext.D.F.ED
open ZoomCalc T.Glide Spool Set

variable [Request] [Design] [Forecast] [Zoom]
variable {T R : Type} [Reps T R] {f : Gateway}
  {q : Place} {t : T}
  {s : Venue f T} {m : T → Motor f.c}

theorem Skipped.zone {b} (h : Skipped s.mesh m b) {p U}
    (a : Zone f U) (price : Cheap p (b t) U) :
    Cheap p ((m t).skip (b t)) U := by
  intro q hq
  by_cases k : s.Live t q
  · exact h.paid (Timing.room s.valid k.bed) k.cover
      (fun z hz => price z (a.hood hq hz)) q Road.hood_self
  · rw [h.clean.blank k]
    exact .zero

def drag (c : Chance) : Bool → ℝ
  | true => 0.034 * c.ω
  | false => 0.266 * c.ω

namespace PureEngine

variable [ArcTheory] (e : PureEngine s.mesh m)
include e

private theorem box' (l : s.Live t q) {k}
    (d : 0.033 * f.c.ω ≤ k)
    (a : (m t).side = false → 0.205 * f.c.ω ≤ k ∧
      f.c.yWidth f.center q.2.1 ≤ k - 0.0002 * f.c.ω) :
    (m t).Box (f.road.hood .regular q) k where
  toRoom := Timing.room s.valid l.bed
  rate _ hz := e.local_pure (l.move hz)
  read := e.hol_read l.cover
  write := e.hol_write l.cover
  time := Timing.time s.valid
  angle h z hz r hr := Timing.angle s.valid hz r (hr.mono (a h).2)
  drag := d
  twice := by
    unfold Motor.ν
    cases h : (m t).side
    · rw [ite_eq_right (by decide)]
      linarith only [(a h).1]
    · rw [ite_eq_left rfl]
      linarith only [d, big f.c, pos f.c]

theorem box (l : s.Live t q) :
    (m t).Box (f.road.hood .regular q) (drag f.c (m t).side) := by
  apply box' e l
  · cases (m t).side <;> unfold drag <;> linarith only [pos f.c]
  · intro h
    rw [h, drag]
    constructor <;> linarith only [Timing.width_y s.valid l.bed, pos f.c]

theorem core (l : s.Live t q)
    (y : f.c.yWidth f.center q.2.1 = f.c.yCore) :
    (m t).Box (f.road.hood .regular q) (0.205 * f.c.ω) := by
  apply box' e l (by linarith only [pos f.c])
  intro
  refine ⟨le_rfl, ?_⟩
  rw [y]
  linarith only [Timing.core s.valid]

theorem region {U} (a : Zone f U) :
    Region s.mesh m t (area U) (drag f.c (m t).side) where
  lo := by cases (m t).side <;> unfold drag <;> linarith only [pos f.c]
  hi := by cases (m t).side <;> unfold drag <;> linarith only [pos f.c]
  cover h l := ⟨_, Road.hood_self, fun _ hz => a.hood h hz,
    e.box l, Venue.Live.cover l⟩

theorem whole (t) : Region s.mesh m t univ (drag f.c (m t).side) :=
  e.region .all

end PureEngine
/-! ## The standard (unrestricted) venue -/

structure Gig (f : Gateway) (T : Type) extends Program f T where
  extra : T → Prop
  straight : T → Prop

omit [Reps T R] in
def Gig.hall (g : Gig f T) : Venue f T where
  toProgram := g.toProgram
  watch _ _ := True
  stable _ := Zone.all
  flare t x := g.extra t ∧ f.road.Act x
  still t x := g.straight t ∧ f.road.Act x
  calm _ := (Zone.const _).inter (Zone.act g.valid)
  scope := univ
  sound _ := False

omit [Reps T R] in
def Program.bare (g : Program f T) : Gig f T where
  toProgram := g
  extra _ := False
  straight _ := False

namespace Gig

abbrev M (g : Gig f T) := g.hall.mesh

variable {A B : Type} [Reps A B] [Arcs A] [Zero A]
  {g : Gig f T} {h : T → Place → A}

theorem lifts (a : g.M.Lit h) :
    Lifts (Function.uncurry h) := a.lifts.mono (fun _ _ => ⟨trivial, trivial⟩)

theorem lift (a : g.M.Lit h) (t) : Lifts (h t) :=
  (lifts a).comp ((LiftsOn.const t).pair .id) (mapsTo_univ ..)

theorem lit
    (hol : ∀ ⦃t q⦄, g.hall.Live t q → ∀ ⦃w⦄, g.hall.Wants t q.2.1 w →
      Hol (h t) (f.road.hood w q))
    (lifts : Lifts (Function.uncurry h))
    (sym : ∀ ⦃t q u y⦄, g.hall.Live t q → g.hall.Move t q.2.1 u y →
      h t (q + (u, 0, y)) = h t q)
    (live : ∀ ⦃t q⦄, h t q ≠ 0 → g.hall.Live t q) : g.M.Lit h :=
  Venue.lit hol (fun _ _ k => k.elim) (lifts.mono (subset_univ _)) sym live

/-- E venues don't need extra tests for independence or larger hoods. -/
def Flat (g : Gig f T) : Prop :=
  ∀ t, ¬ g.extra t ∧ ¬ g.straight t

theorem flat_lit (f0 : g.Flat)
    (a : ∀ t, f.road.LaneAt g.n (g.label t) .regular (h t))
    (lifts : Lifts (Function.uncurry h)) : g.M.Lit h := by
  refine lit ?_ lifts ?_ (fun t _ b => ⟨(a t).bed b, (a t).live b, trivial⟩)
  · intro t q k w d
    cases w
    · exact (a t).hol k.bed
    · exact ((f0 t).1 d.1).elim
  · intro t q u y _ mv
    exact mv.elim (fun m => (a t).period m.1 m.2 _) (fun m => ((f0 t).2 m.1.1).elim)

end Gig

/-! ## Valid input families -/

structure Team (f : Gateway) (T : Type) {R : Type} [Reps T R] extends Program f T where
  b : T → Lane
  a : T → EndData
  fee : ℝ
  input (t : T) : Input f.road (label t) n (b t) (a t)
  rich (t : T) : Earn fee (b t) ∧ Earn fee (a t)
  labels : Lifts label
  lift_b : Lifts (Function.uncurry b)
  lift_a : Lifts (Function.uncurry a)

abbrev Constant (a : EndData) : Prop :=
  ∀ u v x, a (u, x) = a (v, x)

namespace Team

variable (d : Team f T)

def gig : Gig f T where
  toProgram := d.toProgram
  extra t := (d.label t).D ≠ 0 ∧ Glow f.road (d.b t)
  straight t := (d.label t).D ≠ 0 ∧ Still f.road (d.b t) ∧ Constant (d.a t)

theorem flat (e : ∀ t, (d.label t).PureE) : d.gig.Flat :=
  fun t => ⟨fun b => b.1 (e t).d, fun b => b.1 (e t).d⟩

theorem lit : d.gig.M.Lit d.b := by
  refine Gig.lit ?_ d.lift_b ?_ ?_
  · intro t q h w k
    cases w
    · exact (d.input t).bed.hol h.bed
    · exact k.1.2 q k.2
  · rintro t ⟨p, x, z⟩ u y _ (⟨a, b⟩ | ⟨k, rfl⟩)
    · exact (d.input t).bed.period a b _
    · simpa using k.1.2.1 (p + u) p x z k.2
  · exact fun t _ b => ⟨(d.input t).bed.bed b, (d.input t).bed.live b, trivial⟩

theorem still {h : T → Lane} (a : d.gig.M.Lit h)
    (e : (d.label t).D ≠ 0) (b : Still f.road (d.b t)) (c : Constant (d.a t)) :
    Still f.road (h t) :=
  fun u v _ y k => a.still ⟨⟨e, b, c⟩, k⟩ u v y

theorem glow {h : T → Lane} (a : d.gig.M.Lit h)
    (e : (d.label t).D ≠ 0) (b : Glow f.road (d.b t)) :
    Glow f.road (h t) :=
  fun _ k => a.glow ⟨⟨e, b⟩, k⟩

structure Plays (Λp : KC) (h : T → Lane) (z : T → HalfBelt → EndData) : Prop where
  lift_h : Lifts (Function.uncurry h)
  lift_z (s' : HalfBelt) : Lifts (fun x : T × Slice => z x.1 s' x.2)
  solo (t : T) : Light f.road (d.label t) d.n (d.b t) (d.a t) (h t) (z t) Λp

end Team

end Ext.D.F.ED
end

section
namespace ZoomCalc

/-! ## Cutting parameter families -/

variable {T R A B : Type} [Reps T R] [Reps A B] {U : Set T}

theorem lifts_part {g : T → A} :
    letI := Reps.subtype (· ∈ U)
    Lifts (fun t : U => g t) ↔ LiftsOn g U := by
  exact exists_congr fun _ => ⟨fun h t h0 => @h ⟨t, h0⟩ trivial,
    fun h t _ => @h t t.property⟩

variable {X S : Type} [Reps X S]

theorem lifts_part_pair {g : T × X → A} :
    letI := Reps.subtype (· ∈ U)
    Lifts (fun x : U × X => g (x.1, x.2)) ↔ LiftsOn g (U ×ˢ Set.univ) := by
  exact exists_congr fun _ => ⟨fun h x h0 => @h (⟨x.1, h0.1⟩, x.2) trivial,
    fun h x _ => @h (_, _) ⟨x.1.property, trivial⟩⟩

theorem LiftsOn.split_pair {g : T × X → A} {p : T → Prop}
    (k : LiftsOn p U)
    (a : LiftsOn g ({t ∈ U | p t} ×ˢ Set.univ))
    (b : LiftsOn g ({t ∈ U | ¬ p t} ×ˢ Set.univ)) : LiftsOn g (U ×ˢ Set.univ) :=
  (k.comp LiftsOn.id.fst (fun _ h => h.1)).split
    (a.mono fun _ h => ⟨⟨h.1.1, h.2⟩, trivial⟩)
    (b.mono fun _ h => ⟨⟨h.1.1, h.2⟩, trivial⟩)

theorem LiftsOn.vac [Zero A] {g : T → A} (h : ∀ t ∈ U, False) : LiftsOn g U :=
  (LiftsOn.const 0).congr (fun _ hx => (h _ hx).elim)

end ZoomCalc
end

namespace Ext.D.F.ED

open ZoomCalc Spool T.Glide Set

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

/-- Property of labels which we can split on in liftability arguments. -/
def Splits (P : f.register.Label → Prop) : Prop :=
  ∀ ⦃T R : Type⦄ [Reps T R] {U : Set T} {ℓ : T → f.register.Label},
    LiftsOn ℓ U → LiftsOn (P ∘ ℓ) U

namespace Slate

variable (s : Slate f.road) (Λp : KC)

def Tuned (P : f.register.Label → Prop) : Prop :=
  ∀ ⦃T R : Type⦄ [Reps T R] [Nonempty T] (d : Team f T),
    (∀ t, P (d.label t)) →
    d.Plays Λp (fun t => s.h (d.label t) (d.b t) (d.a t)) (fun t => s.z (d.label t) (d.b t) (d.a t))

variable {s Λp} {P : f.register.Label → Prop}

private theorem solo (g : s.Tuned Λp P) (v : f.c.Valid) (w : f.Won)
    {n ℓ b a} (i : Input f.road ℓ n b a) (e : P ℓ) :
    Light f.road ℓ n b a (s.h ℓ b a) (s.z ℓ b a) Λp := by
  obtain ⟨p, r⟩ := i.rich
  let d : Team f K := ⟨⟨_, fun _ => ℓ, i.cap, v, w⟩, fun _ => b, fun _ => a,
    p, fun _ => i, fun _ => r, .const _,
    i.lifts_b.comp (.snd .id) (mapsTo_univ ..),
    i.lifts_a.comp (.snd .id) (mapsTo_univ ..)⟩
  exact (g d (fun _ => e)).solo 0

variable {T R : Type} [Reps T R]

private theorem family (g : s.Tuned Λp P) (v : f.c.Valid) (w : f.Won)
    {U : Set T} {n} {ℓ : T → f.register.Label} {b : T → Lane} {a : T → EndData} {p}
    (i : ∀ t ∈ U, Input f.road (ℓ t) n (b t) (a t))
    (earn : ∀ t ∈ U, Earn p (b t) ∧ Earn p (a t))
    (labels : LiftsOn ℓ U)
    (lb : LiftsOn (Function.uncurry b) (U ×ˢ univ))
    (la : LiftsOn (Function.uncurry a) (U ×ˢ univ))
    (c : ∀ t ∈ U, P (ℓ t)) :
    LiftsOn (fun x => s.h (ℓ x.1) (b x.1) (a x.1) x.2) (U ×ˢ Set.univ) ∧
      ∀ k, LiftsOn (fun x => s.z (ℓ x.1) (b x.1) (a x.1) k x.2) (U ×ˢ Set.univ) := by
  rcases U.eq_empty_or_nonempty with rfl | h
  · rw [empty_prod, empty_prod]
    exact ⟨.vac (fun _ h => h), fun _ => .vac (fun _ h => h)⟩
  let := Reps.subtype (· ∈ U)
  have := h.to_subtype
  let d : Team f U := ⟨⟨n, fun t => ℓ t, (i _ h.some_mem).cap, v, w⟩,
    fun t => b t, fun t => a t, p, fun t => i _ t.property, fun t => earn _ t.property,
    lifts_part.mpr labels, lifts_part_pair.mpr lb, lifts_part_pair.mpr la⟩
  have y := g d (fun t => c _ t.property)
  exact ⟨lifts_part_pair.mp y.lift_h, fun k => lifts_part_pair.mp (y.lift_z k)⟩

theorem split {Q : f.register.Label → Prop} (sp : Splits Q)
    (a : s.Tuned Λp (fun t => P t ∧ Q t))
    (b : s.Tuned Λp (fun t => P t ∧ ¬ Q t)) :
    s.Tuned Λp P := by
  intro T R _ _ d e
  have x := sp d.labels
  have ya := family a d.valid d.won
    (fun _ _ => d.input _) (fun _ _ => d.rich _)
    (d.labels.mono (subset_univ _)) (d.lift_b.mono (subset_univ _))
    (d.lift_a.mono (subset_univ _))
    (U := {t ∈ (univ : Set T) | Q (d.label t)}) (fun t h => ⟨e t, h.2⟩)
  have yb := family b d.valid d.won
    (fun _ _ => d.input _) (fun _ _ => d.rich _)
    (d.labels.mono (subset_univ _)) (d.lift_b.mono (subset_univ _))
    (d.lift_a.mono (subset_univ _))
    (U := {t ∈ (univ : Set T) | ¬ Q (d.label t)}) (fun t h => ⟨e t, h.2⟩)
  refine ⟨?_, fun k => ?_, fun t => ?_⟩
  · exact (x.split_pair ya.1 yb.1).mono (fun _ _ => ⟨trivial, trivial⟩)
  · exact (x.split_pair (ya.2 k) (yb.2 k)).mono (fun _ _ => ⟨trivial, trivial⟩)
  · by_cases h : Q (d.label t)
    · exact solo a d.valid d.won (d.input t) ⟨e t, h⟩
    · exact solo b d.valid d.won (d.input t) ⟨e t, h⟩

theorem ready [ArcTheory] (v : f.c.Valid) (w : f.Won)
    (g : s.Tuned Λp (fun _ => True))
    (bar : ∀ ℓ b a, s.solve (-ℓ) (barLane b, star a) =
      (barLane (s.h ℓ b a), star (s.z ℓ b a))) :
    s.Ready Λp where
  bar := bar
  light i := solo g v w i trivial
  arc ok _ := s.arc (fun i => solo g v w i trivial) ok
  family i e l b a := family g v w i e l b a (fun _ _ => trivial)

end Slate

theorem splitD : Splits (f := f) (·.PureD) := by
  intro _ _ _ _ _ h; exact h.label_pureD

theorem splitE : Splits (f := f) (·.PureE) := by
  intro _ _ _ _ _ h; exact h.label_pureE

theorem splitSide : Splits (f := f) (·.D ≠ 0) := by
  intro _ _ _ _ _ h; exact h.labelD.ne (.const 0)

/-! ## The three motors -/

def blue (r : Road) (Λp : KC) (ℓ : r.r.Label) : Motor r.c where
  Λ := Λp
  p := r.momentum ℓ
  τ q := mom r ℓ q 0
  side := true
  resonates := true

def red (r : Road) (Λp : KC) (ℓ : r.r.Label) : Motor r.c where
  Λ := Λp
  p := r.momentum ℓ
  τ := rad r ℓ
  side := false
  resonates := true

def grey (c : Chance) (Λp : KC) (side : Bool) (P : Chance.Covector) : Motor c where
  Λ := Λp
  p := P
  τ := 0
  side := side
  resonates := false

abbrev greyOn (r : Road) (Λp : KC) (ℓ : r.r.Label) :=
  grey r.c Λp ℓ.side (r.momentum ℓ)

open scoped Matrix ComplexConjugate

variable {r : Road} {Λp : KC} (h : conj Λp = Λp) (ℓ : r.r.Label)

theorem mom_neg (q) : mom r (-ℓ) q = -mom r ℓ q := by
  funext; simp [mom]

theorem rad_neg (q) : rad r (-ℓ) q = -rad r ℓ q := by
  simp [rad, mom_neg, Matrix.mulVec_neg]

include h

theorem blue_bars : (blue r Λp ℓ).Bars (blue r Λp (-ℓ)) :=
  ⟨h, Road.momentum_neg .., fun q => by
    simp only [blue, mom_neg, Pi.neg_apply, neg_neg]; exact KC.conj_ofK _, Eq.refl true, Eq.refl true⟩

theorem grey_bars : (greyOn r Λp ℓ).Bars (greyOn r Λp (-ℓ)) :=
  ⟨h, Road.momentum_neg r ℓ,
    fun _ => (map_zero conj).trans (neg_zero (G := KC)).symm,
    Register.Label.side_neg (ℓ := ℓ), Eq.refl false⟩

theorem red_bars : (red r Λp ℓ).Bars (red r Λp (-ℓ)) :=
  ⟨h, Road.momentum_neg .., fun q => by
    simp only [red, rad_neg, neg_neg]
    exact (red r Λp ℓ).boost q 2, Eq.refl false, Eq.refl true⟩

omit h

theorem echo_feed (s z) :
    echo r ℓ s z = (red r 0 ℓ).feed (fun q => rho r s q.2.1 • z (q.1, q.2.2)) := rfl

@[simp] theorem echo_zero (s) : echo r ℓ s 0 = 0 := by
  simp [echo_feed]
  exact (red r 0 ℓ).lin_feed.map_zero

theorem EndE.zero : EndE r ℓ 0 where
  trace _ _ := ⟨fun ne => (ne rfl).elim, fun _ _ => .const _, fun _ _ _ => rfl⟩
  quiet _ := rfl

variable [TransferTheory] [FilterTheory] [ArcTheory] [Bare.Theory] [SW.Theory]
variable {T R : Type} [Reps T R]

theorem Team.mixed (d : Team f T)
    (nd : ∀ t, ¬ (d.label t).PureD)
    (ne : ∀ t, ¬ (d.label t).PureE)
    (e : Mixed d.gig.M (fun t => greyOn f.road Λp (d.label t))) :
    d.Plays Λp (fun t => (greyOn f.road Λp (d.label t)).skip (d.b t)) (fun _ _ => 0) := by
  have k := e.solve d.gig.hall.space d.lit (fun t => (d.rich t).1)
  refine ⟨Gig.lifts k.clean, fun _ => .const 0, fun t => ?_⟩
  have za := Zone.act d.valid
  have still := d.still (t := t) k.clean
  have glow := d.glow (t := t) k.clean
  exact {
    lane := k.clean.lane (fun _ => trivial)
    ends _ := EndE.zero _
    lifts := Gig.lift k.clean t
    lifts_z _ := .const 0
    slice := k.slice t
    test q _ := by
      simp only [echo_zero, Pi.zero_apply, Finset.sum_const_zero, sub_zero]
      exact k.test t q
    trace h := (ne t h).elim
    launch nz eq := (nd t ⟨_, _, nz, eq⟩).elim
    still := still
    glow := glow
    price h _ := ⟨k.price h, fun _ _ => Price.zero⟩
    act h _ := ⟨k.zone za h, fun _ _ => Price.zero⟩
    half _ h _ := ⟨k.zone (Zone.half d.valid _) h, fun _ => Price.zero⟩
    half_act _ h _ := ⟨k.zone (za.inter (Zone.half d.valid _)) h, fun _ => Price.zero⟩
    quiet _ := k.zone (Zone.quiet d.valid)
    gap _ h _ := k.zone (Zone.center d.valid) h
    quiet_act _ := k.zone (za.inter (Zone.quiet d.valid))
    outlet _ := k.zone (Zone.outlet d.valid)
    principal h := (ne t h).elim
    short h := (ne t h).elim
  }

end Ext.D.F.ED

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
