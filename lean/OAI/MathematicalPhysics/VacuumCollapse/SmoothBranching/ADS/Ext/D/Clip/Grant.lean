module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Setting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.RescueBroker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.FoyerFacing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Vault
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Stamping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Balcony
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierErosion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Wake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastProduce
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierPass

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Cabinet.ClipChamber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterTally
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Licensing the low chamber

Geometry for the next L packet set with or without A,
with the width tests for working even at the lip depths.

* A chit per pen: movement and angular control.
* `criterion`: having our chits, cabinet checks and portfolio
  suffices, including for symmetry and rescue licensing.
* Short chits; joint licensing with long pens (`LongGrant.merge`):
  reduces to long chits and the outer license.
* `purchase`: the relay order we need. Main lane.
* Weather proof (`split`): our special-width probes are either
  awake probes or in the aperture; the agreement through several
  L depth units is convenient here.
* Long chits via the fixed-depth connector geometry; extension of
  the pose checks to the requested weather (even the challenges
  near a probe in the aperture can't hit the relevant markers).
* `buy`: incorporate the relay and conclude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open ZoomCalc Silo Stage Stage.Scenario Silo.Passport Relay

/-! ## Chamber accounts -/

variable [Request] [Design] [Forecast] [Zoom]

theorem toll_valid (s : Slip) :
    (toll s).Valid s.year ((toll s).fee * c 72) := by
  have h := Toll.base_thin s.year
  have hmin : s.year.uCap ≤ (toll s).charge := by
    change s.x / s.page.v 244.4 ≤ s.x * c 70
    eprice [s.pos]
  exact ⟨hmin, by change s.x * c 70 ≤ s.x * c 99; eprice [s.pos],
    rfl, h.fee_nonneg, le_rfl, hmin, le_rfl, le_trans (add_le_add_left h.start _) h.finish⟩

theorem probe_fee {s : Slip} (h : s.Sequence) :
    wakeFee s (toll s) ≤ ζ s ∧ 2 * span s + upkeep s ≤ 1000 * (toll s).charge := by
  have hc : (toll s).cap ≤ s.x / (s.oldPage.v 244.4 : ℝ) :=
    div_le_div_of_nonneg_left s.pos.le
      (Nat.cast_pos.mpr (s.oldPage.pos (by decide +kernel)))
      (Nat.cast_le.mpr (h.page.le _))
  constructor
  · rw [wakeFee, s.prices_room, ζ]
    eprice [s.pos, hc]
  · change 2 * s.dialPrices.δ + (s.x / s.oldPage.v 244.85) / 1e8 ≤ 1000 * (s.x * c 70)
    eprice [s.pos, h.delta_lt_x]

theorem Backplate.solid [ArcTheory] {s : Slip} {c : Hall K} {f : Sky → Cloth K}
    (b : Backplate c s f) {p} (hp : p ∈ extra c.ann s) :
    Tabs.Solid p.scale (fun i => Function.uncurry f (p.visit i)) := by
  obtain ⟨q, ⟨u, hp, he⟩, rfl⟩ := hp
  let m := Function.uncurry f ∘ q
  have h : Arc m := (b.arc hp (fun t => (q t).1)).congr fun t ht => congrArg _ (he t ht).symm
  refine ⟨fun i j => (h.apply i).apply j, Tabs.arc_firm.mpr ?_⟩
  have k (t) : Healthy (m t) := b.healthy ..
  have d t : Price 0 (m t).det := by simpa only [mul_zero] using (k t).price.detZ
  refine ⟨0, ⟨d 0, (k 0).det_low⟩, ?_⟩
  rw [add_zero]
  exact fun _ ht => h.detZ.high_sub_zero (fun _ _ => (d _).sub (d _)) ht

/-! ## Moving observer on a connector -/

open Rotate T.Glide
omit [Forecast]
variable {g : Ann K} {w : ℝ} (h : g.Regular w) (i : Passport.Sky) {d : Dial K}
include h

section
omit [Request] [Design]
theorem wind_level (x) : g.level ((wind i).pos x) = g.level x := by
  rw [wind, Iso.pos_az_eq, Ann.level, h.pitch_time, h.pitch_rot]
  rfl

theorem wind_admit {x j} :
    d.Admit g j ((wind i).pos x) ↔ d.Admit g j x := by
  rw [wind, Iso.pos_az_eq, Dial.admit_shift h]

end

theorem wind_tide {v : Wing K} (t : Fly.Tide g d v) :
    Fly.Tide g d (Breeze.wing (wind i) v) := by
  have pos (a) :
      (wind i).pos ((Breeze.wing (wind i) v).chart.pos a) = v.chart.pos a :=
    (wind i).pos_pos_symm _
  have sw {x y} (hs : Geo.Swoop (Breeze.wing (wind i) v) x y) :
      Geo.Swoop v ((wind i).pos x) ((wind i).pos y) := by
    obtain ⟨l, s, r, a, b, rfl, rfl, c⟩ := hs
    rw [pos, pos]
    exact ⟨l, s, r, a, b, rfl, rfl, c⟩
  constructor
  · intro a ha
    rw [← wind_level h i, pos]
    exact t.floor ha
  · intro x y hs
    simpa only [wind_level h] using t.level (sw hs)
  · intro x y j hs
    simpa only [wind_level h, wind_admit h] using t.admit (j := j) (sw hs)
  · intro a ha he
    rw [← wind_level h i, ← wind_admit h i, pos]
    exact t.canvas a ha he

end
section
open scoped KArith
open ZoomCalc Silo Stage Stage.Scenario Silo.Passport

variable [Request] [Design] [Forecast] [Zoom] [Block]
variable [Relay.Press] [T.Disk.Engine] [Geo.Widget] [Relay.Head] [RSky.Lamp]
variable [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Script] [Cast] [NomNext] [Desk] [Desk.Compact] [Scenario] [Hand]

attribute [local instance] Scenario.calendar
abbrev z := Calendar.slip 1

/-- Our portfolio and weather. -/
abbrev vp := file ahead .full true
abbrev rate := toll z
abbrev climate := weather hall.ann z (1000 * rate.charge)

abbrev Short (l : Year.Cell) := l ∈ (cabinet false).cells
abbrev Both (l : Year.Cell) := l ∈ (cabinet true).cells

abbrev L := z.dial.Ldiam

structure Zone (l : Year.Cell) : Prop where
  plain (a) : (vp.stave l a).tiled = false
  lit (a e i) : let w := (vp.stave l a).wing e
    0 < w.chart.light i →
      hall.level (w.chart.pos i) ∈ Set.Icc (-6 * L) (1.45 * L)

abbrev rides (l e m) := Geo.Echo.rideOp (vp.ruling l e) m

/-- Each short-chord motion has the L guarantees; the others
can be long-arc motions instead. In both cases we want the angular
test. Short chords must also have the zone control. -/
structure Chit (l : Year.Cell) : Prop where
  motion (e) {m : DSL.Move} : m.Legal rate.wide →
    (∀ i, Geo.Echo.Made (vp.ruling l e i)) →
    Shutter hall.ann z (rides l e m) ∧
    (LGood hall.ann z (rides l e m) ∨ (¬ Short l ∧ AGood hall.ann z (rides l e m)))
  optic {x r u p} : Ray z x r u p → AGap hall.ann z x r u p →
    ∀ a : K → Sky, Pen.Glass.Probe r (vp.leaflet.tau l) (vp.base ∘ a)
      (vp.stave l ∘ a) (vp.band l ∘ a) (hall.ann.pocketChart ∘ u) p
  zone : Short l → Zone l

structure Base : Prop where
  bed : Backplate hall z vp.base
  width : UniformZ (1000 * rate.charge) (Function.uncurry vp.base)

structure Grant : Prop extends Base where
  portfolio : vp.Valid climate rate (cabinet true).cells
  pen {l} : Both l → Chit l

/-! ## Chamber authorization -/

theorem both {active} : (cabinet active).cells ⊆ (cabinet true).cells := by
  cases active
  · exact cells_mono
  · exact fun _ => id

namespace Grant
variable (h : Grant) (active : Bool)
include h

theorem arcade [ArcTheory] [Geo.Echo.SlideTheory] :
    Arcade hall.ann z active (cabinet active).air where
  cue hf _ _ hx := Hears.clear hf hx
  shutter := by
    rintro _ ⟨l, hl, e, _, hm, rfl⟩
    exact ((h.pen (both hl)).motion e hm
      (Geo.Echo.SlideTheory.palette (h.portfolio.admitted (both hl) e).quality ())).1
  move := by
    rintro _ ⟨l, hl, e, _, hm, rfl⟩
    rcases ((h.pen (both hl)).motion e hm
      (Geo.Echo.SlideTheory.palette (h.portfolio.admitted (both hl) e).quality ())).2 with
      q | ⟨ns, q⟩
    · exact .inl q
    · exact .inr ⟨by cases active; exact (ns hl).elim; rfl, q⟩

variable [T.Glide.Early] [FrontTheory] [ArcTheory]

theorem checked : (cabinet active).Checked vp climate where
  year := rfl
  scene := rfl
  cue := rfl
  layers := ⟨le_rfl, fun _ => Fin.zero_le _, fun _ => Fin.zero_le _⟩
  price := by
    have := Calendar.dw_nonneg
    exact (FrontTheory.conditions.coins.lam.price.mono (show 0 ≤ _ by positivity)).ofK
  real := by change starRingEnd KC (hall.lam : KC) = hall.lam; simp
  valid := toll_valid z
  charge := rfl
  weather := weather_valid _ _ _
  broad := Set.subset_union_left
  good := h.portfolio.mono both
  healthy := h.bed.healthy
  width := h.width
  solid q := h.bed.solid (extra_of q)

variable [ElemTheory] [Tabs.Theory] [Pen.Glass.Theory]

theorem ready : (cabinet active).Open := (h.checked active).openned

theorem eye [Pen.Press] [Pen.Chief] [Studio.CrewTheory] :
    Eye hall.ann z (cabinet active).back := by
  have b := h.bed.toBalcony
  apply eye_pool b.benches b.pit_pos
  · obtain ⟨w, hw⟩ := (h.ready active).backdrop.1
    intro f hf a y
    have u := hw f (Counter.Pool.seed hf)
    have ha : HolAt (fun z' => (a, z')) y := HolAt.pair (HolAt.const _) HolAt.id
    have k : HolAt (Function.uncurry f) (a, y) := ⟨w, u.hol _⟩
    exact k.comp ha
  · rintro _ (⟨l, hl, i⟩ | ⟨l, hl, i⟩) x e u p hr hg a
    · exact (Pen.Glass.Theory.probe ((h.pen (both hl)).optic hr hg a) i).1.ofK
    · exact (Pen.Glass.Theory.probe ((h.pen (both hl)).optic hr hg a) i).2.ofK

end Grant

namespace Grant

variable (h : Grant) {l : Year.Cell}
include h

theorem legal (hl : Short l) (a) :
    Stave.Legal (vp.gear rate l) (vp.base a) (vp.stave l a) :=
  (h.portfolio.each (both hl)).quality.legal a

theorem zone (hl : Short l) : Zone l := (h.pen (both hl)).zone hl

theorem canvas (hl : Short l) {a e i}
    (hi : 0 < ((vp.stave l a).wing e).canvas i) :
    hall.level (((vp.stave l a).wing e).chart.pos i) ∈ Set.Icc (-6 * L) (1.45 * L) :=
  (h.zone hl).lit a e i (by rw [((h.legal hl a).wing e).aperture.light hi]; exact one_pos)

theorem dark (a) {x} (hx : 1.49 * L ≤ hall.level x) :
    (cabinet false).Dark a x where
  tiled l hl := (h.zone hl).plain a
  away l hl e k i := by
    change (vp.stave l a).Face e k i → ((vp.stave l a).wing e).hit k i ≠ x
    rintro face rfl
    have legal := h.legal hl a
    have hp := (legal.wing e).plain (legal.tiled.symm.trans ((h.zone hl).plain a))
    rw [Wing.hit, Wing.enter, hp.skew, Pi.zero_apply, Pi.zero_apply, add_zero] at hx
    have hh := (h.canvas hl face.canvas_pos).2
    have : 0 < L := ld_pos z
    karith [this, le_trans hx hh]

theorem apron [Cal.ZoomTheory] (hl : Short l) (a e x)
    (hx : Studio.Rescue.InApron ((vp.stave l a).wing e) 1 x) :
    Raw.E (cabinet true).Λ ((cabinet true).venue a) x = 0 := by
  obtain ⟨_, i, rfl, _, hi⟩ := hx
  obtain ⟨u, v⟩ := h.canvas hl (lt_of_lt_of_le (by karith) hi)
  refine h.bed.raw a (abs_le.mpr ⟨?_, v.trans ?_⟩)
  · rw [← neg_mul]
    exact u
  · exact mul_le_mul_of_nonneg_right (by karith) (ld_pos _).le

end Grant

open Geo

/-! ## The two kinds of pens -/

abbrev vintage := ahead.toTicket.vintage

theorem inner_iff {l} : l ∈ inner (cabinet true).cells ↔ Short l := by
  rw [mem_inner, mem_cabinet, Short, mem_cabinet]
  constructor
  · rintro ⟨⟨hm, h | ⟨_, h⟩⟩, hv⟩
    · exact ⟨hm, .inl h⟩
    · rw [h] at hv
      contradiction
  · rintro ⟨hm, h | ⟨h, _⟩⟩
    · exact ⟨⟨hm, .inl h⟩, by rw [h.1]; decide⟩
    · cases h

namespace Short
variable {l : Year.Cell} (hl : Short l)
include hl

theorem cell : l ∈ Silo.cells Scenario.lane .full := (mem_cabinet.mp hl).1

theorem rank : l.rank = 0 ∧ ¬ isLip l := by
  rcases (mem_cabinet.mp hl).2 with h | ⟨h, _⟩
  · exact h
  · cases h

theorem sector : Silo.sector ahead.hall.lane l = .inner :=
  sector_inner.mpr (by rw [hl.rank.1]; decide)

theorem member : l ∈ vintage.cells :=
  ((mem_cells_inner hl.sector).mp hl.cell).1

theorem low : row l = .low := by
  obtain ⟨hr, hn⟩ := hl.rank
  have hx : ¬ c 49 ≤ l.color.val := fun h => hn (decide_eq_true ⟨hr, h⟩)
  rw [row, hr, Fin.val_zero, ite_eq_left rfl, ite_eq_right hx]

theorem band (i) : vp.band l i = fun _ => bandK z := by
  change Passport.band (ahead.band .full l) i = _
  unfold Brochure.band Ticket.band
  rw [hl.sector]
  rfl

variable [Warrant] (w : Wiring vintage)

theorem latch (e) : Latch hall.ann z (w.skein false l e) where
  ann := rfl
  spun := (w.stamp false hl.member).spun e
  pitch := rfl
  fee := by change (row l).fee z = _; rw [hl.low]; rfl
  cut := by change (row l).cut z false = _; rw [hl.low]; rfl
  ζ := rfl
  diam := (z.pattern_diam _ _).trans (by rw [hl.low]; rfl)
  axial := by change (row l).k = _; rw [hl.low]; rfl

theorem posted : Posted w.toLayout false l (vp.stave l) := by
  change Posted _ false l (Passport.stave (ahead.stave .full l))
  unfold Brochure.stave Ticket.stave
  rw [hl.sector]
  exact (w.stamp false hl.member).sky

omit [Warrant] in
theorem ballast {x} (hx : x ∈ vintage.ballast l) :
    InRange z x ∧ x ∈ Set.Icc (-6 * L) (1.45 * L) := by
  rw [Vintage.ballast, hl.low] at hx
  change x ∈ Set.Icc (-0.25 * L) (1.2 * L) at hx
  have hp : 0 < L := ld_pos z
  constructor
  · intro r hr
    have : 0 < K.real r := by simpa only [map_zero] using K.real_strictMono hr
    have h : K.real 0.3 = 0.3 := by
      simpa only [NNRat.cast_ofScientific] using map_nnratCast K.real 0.3
    rw [map_sub, map_add, map_neg, h, map_ofNat]
    constructor
    · karith [this * hp, hp, hx.1]
    · karith [this * hp, hp, hx.2]
  · constructor
    · karith [hp, hx.1]
    · karith [hp, hx.2]

include w

theorem chit [Geo.Pair] [Geo.Echo] (b : Balcony hall.ann z) :
    Chit l := by
  have t := hl.posted w
  have s := w.stamp false hl.member
  have legal i e := s.legal (t.holds i e)
  have lit (i e a) (ha : 0 < ((vp.stave l i).wing e).chart.light a) :=
    hl.ballast (s.bound (t.holds i e) (by rwa [(legal i e).pad_at ha])).1
  refine ⟨fun e _ hm made => ?_, fun hr _ a => ?_, fun _ => ?_⟩
  · have h₁ := (toll_valid z).wide_nonneg
    have h₂ : 1e10 * rate.wide ≤ ζL z :=
      w.fresh.seq.wide (toll_valid z)
    have p := (hl.latch w e).motion b (fun i => t.holds i e) made
      (fun i a ha => b.mem_atrium.mpr (lit i e a ha).1)
      (fun _ _ leg => (hl.ballast (s.child leg)).1) hm h₁ (by karith [h₁, h₂])
    exact ⟨p.1, .inl p.2⟩
  · refine Latch.probe (hl.latch w) b (fun i => by rw [t.sail i]) hl.band
      ?_ t.holds legal hr a _ _
    have h : ExactPrice (pit z) z.dial.pi := ExactPrice.mon _
    exact_mod_cast h.pow 3
  · exact ⟨t.tiled, fun i e a ha => (lit i e a ha).2⟩

end Short

/-! ## From the grant to the requested guarantees -/

abbrev batch : Fin (cabinet true).staff.size :=
  ⟨0, by change 0 < 32 * _; eprice []⟩

theorem booth_eq [Pen.Press] [Pen.Chief] (l e) :
    (cabinet true).booth sync l e batch false = booth l e := by
  unfold Studio.Cabinet.booth booth
  refine congrArg (fun slots => Studio.Rescue.Booth.mk _ slots _) (Set.ext fun s => ?_)
  constructor
  · rintro (⟨ha, hb, _⟩ | ⟨h, _⟩)
    · exact ⟨ha, hb⟩
    · cases h
  · rintro ⟨ha, hb⟩
    left
    exact ⟨ha, hb, Prod.ext s.yes.2.2.2.1 (Fin.ext s.yes.2.2.2.2)⟩

section

variable [T.Glide.Early] [Relay.Loom] [NomNow] [Passport.Future]
variable [Rotate.GlassTheory] [ArcTheory]

theorem facing (active) {a b i} (hi : sync a b i) :
    (cabinet active).Facing a b i := by
  obtain ⟨t, r, ht, hr, rfl⟩ := hi
  unfold Sky.turn
  rw [Rotate.Iso.symm_az, ← Rotate.Iso.az_add, ← Rotate.Iso.az_add]
  have e (x y s : K) : y + (x + s + -y) - x = s := by abel
  rw [← e (a 0) (b 0) t] at ht
  rw [← e (a 1) (b 1) r] at hr
  exact ⟨Passport.Future.get.nom_breeze ht hr,
    fun _ hl => Passport.Future.get.cell_breeze (mem_cabinet.mp hl).1 ht hr⟩

variable [FrontTheory] [ElemTheory] [Tabs.Theory] [Pen.Glass.Theory]
variable [Cal.ZoomTheory] [Pen.Press] [Pen.Chief] [Studio.RescueTheory]

theorem Grant.hard (h : Grant) {l} (hl : Short l) (e) :
    Studio.Rescue.HardCard ∅ z.year 0 (booth l e) := by
  have hok : (cabinet true).enabled l (false, batch) :=
    ⟨both hl, rfl, hl.rank.1, hl.rank.2, rfl, rfl⟩
  have close := (h.legal hl 0).tiled.symm.trans ((h.zone hl).plain 0)
  have card := (h.ready true).hardCard sync l e batch
    (fun _ _ _ => facing true) hok close fun a x hx => by
      rw [h.apron hl a e x hx]
      exact Price.zero
  rwa [cabinet_drive, hl.rank.1, booth_eq] at card

end

section
variable [T.Glide.Early] [Relay.Loom] [NomNow] [Passport.Future]
variable [Rotate.GlassTheory] [ArcTheory] [Echo.SlideTheory]
variable [FrontTheory] [ElemTheory] [Tabs.Theory] [Pen.Glass.Theory]
variable [Cal.ZoomTheory] [Pen.Press] [Pen.Chief] [Studio.RescueTheory] [Studio.CrewTheory]

omit [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] in
theorem criterion (h : ∀ [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand], Grant) : Valid where
  ready active := h.ready active
  healthy _ := h.bed.healthy
  agree _ a _ hx := h.bed.agree a
    (hx.trans (mul_le_mul_of_nonneg_right (by karith) (ld_pos _).le))
  venue active := (h.checked active).venue_width
  arcade active := h.arcade active
  eye active := h.eye active
  nom active _ _ _ hi := (facing active hi).nom
  cell active _ _ _ hi := (facing active hi).cell
  sync active _ _ _ hi := (h.ready active).sync (facing active hi)
  hard hl := h.hard hl
  quiet _ ht _ hd _ _ hx := (h.ready false).empty ht (h.dark _ hx.1) hd _
end

/-! ## Joint licensing with the outer cells -/

abbrev Long (l : Year.Cell) := l ∈ outer (cabinet true).cells

theorem Long.rank {l} (hl : Long l) : l.rank = 4 := by
  obtain ⟨hl, hv⟩ := mem_outer.mp hl
  rcases (mem_cabinet.mp hl).2 with h | ⟨_, h⟩
  · rw [h.1] at hv
    contradiction
  · exact h

structure LongGrant : Prop where
  outer : Outer climate rate vp (cabinet true).cells hall.ann (zone vintage) rate.η
  chit {l} : Long l → Chit l

section
variable [T.Glide.Early] [NomNow] [NextDraw]

omit [Relay.Press] [T.Disk.Engine] [Widget] [Relay.Head] in
theorem fresh : vintage.Fresh := NextDraw.later.fresh

theorem lining [ElemTheory] : Lining rate.charge vp.base hall.ann (zone vintage) := by
  suffices advance ≤ rate.charge from
    (NextDraw.later.coat.mono this).lining fresh
  have hs : (Calendar.slip 0).SendsTo z := Calendar.sendsTo Calendar.today
  change (Calendar.slip 0).x * c 98 ≤ z.x * c 70
  rw [hs.x]
  eprice [(Calendar.slip 0).pos]

variable [ElemTheory] [T.Fill.Entry]

theorem base_valid : Base where
  bed := {
    toBalcony := balcony
    healthy := lining.healthy
    vacuum := T.Fill.Entry.holds.vacuum
    agree := fun a x hx => lining.quiet a (hx.trans (by
      change 9 * z.dial.Ldiam ≤ 2 * z.dial.Hdiam
      karith [balcony.floor, ld_pos z])) }
  width := lining.uniform.mono' (by change z.x * c 70 ≤ 1000 * (z.x * c 70); eprice [z.pos])

theorem LongGrant.merge [Ward] [Warrant] [ArcTheory] [Geo.Pair] [Geo.Echo]
    (h : LongGrant) : Grant := by
  obtain ⟨w⟩ := fresh.wiring
  have ht := toll_valid z
  have hc : z.x * c 69 ≤ rate.charge := by
    change _ ≤ z.x * c 70
    eprice [z.pos]
  have m : MarginD vintage false (cabinet true).cells rate rate.η :=
    MarginD.self fresh.seq ht hc ⟨ht.fee_nonneg.trans ht.fee_max, le_rfl⟩ false
  have pf : ClearD w false climate rate vp (cabinet true).cells rate.η :=
    ⟨weather_valid _ _ _,
     fun _ hq => base_valid.bed.solid (extra_of hq),
     fun l hl e => ((inner_iff.mp hl).latch w e).fair balcony _ _ (by
       have g : 10 * (rate.wide + 2 * rate.η) ≤ ζL z := m.limit
       karith [g, ζL_pos z])⟩
  have h₁ := inner_file (b := ahead) (q := .full)
    (fun _ hl => (mem_cabinet.mp hl).1) lining m pf
  refine ⟨base_valid, h₁.merge h.outer, fun hl => ?_⟩
  rcases inner_or_outer hl with hi | ho
  · exact (inner_iff.mp hi).chit w balcony
  · exact h.chit ho

end

/-! ## Purchasing the long pens -/

open Relay

theorem Long.cell {l} (hl : Long l) : l ∈ Silo.cells lane .full :=
  (mem_cabinet.mp (mem_outer.mp hl).1).1

theorem aside
    (hr : ∀ l ∈ T.Disk.Engine.cells, l.rank = 3)
    (hn : lane ≠ .main) :
    LongGrant := by
  have no {l} (hl : Long l) : False := by
    have h := sector_disk.mpr ⟨(mem_outer.mp hl).2, hn⟩
    have h3 := hr l ((mem_cells_disk h).mp hl.cell)
    rw [hl.rank] at h3
    contradiction
  refine ⟨⟨?_, fun hl => (no hl).elim⟩, fun hl => (no hl).elim⟩
  rw [Finset.eq_empty_iff_forall_notMem.mpr (fun _ => no)]
  exact Portfolio.valid_empty

abbrev pl : Lot := ⟨.full, true, (cabinet true).cells⟩
abbrev purchase : Relay.Order := Relay.Order.single laterBill pl rate

variable (main : lane = .main)
include main

theorem sectorLong {l} (hl : Long l) : sector ahead.hall.lane l = .relay :=
  sector_relay.mpr ⟨(mem_outer.mp hl).2, main⟩

theorem in_stock {l} (hl : Long l) : l ∈ Relay.Press.cells .full :=
  (mem_cells_relay (sectorLong main hl)).mp hl.cell

theorem paid [Forecast.Ready] : purchase.Paid where
  solo _ := rfl
  pair h := by cases h
  rate := ⟨(toll_valid z).charge_max, .inl rfl⟩
  paid := by
    suffices v : pl.Paid laterBill rate from fun d => by cases d <;> exact v
    refine ⟨fun _ => in_stock main, fun l hl => ?_⟩
    rw [Long.rank hl]
    have hi : Calendar.Run 1 := Calendar.today.next
    have k := Calendar.tailored main hi
    have hd := dw_mul main hi
    have hs : (Calendar.slip 0).SendsTo z := Calendar.sendsTo Calendar.today
    change Roomy rate 1 z advance .full 4
    refine ⟨?_, fun _ => ?_, by intro h; contradiction,
      1, .inr rfl, (toll_valid z).charge_max, .inl rfl⟩
    · change _ ≤ z.x * c 70
      unfold advance
      rw [← hs.old]
      have block : z.old * c 98 + z.fee.finer ≤ z.x := by
        eprice [k.finer_old, k.old_mul, k.old_pos]
      eprice [z.pos, hd, block]
    · change 10^100 * (z.x * c 25) ≤ z.x * c 70
      eprice [z.pos]

theorem ok [Forecast.Ready] [T.Glide.Early] [NomNow] [NextDraw] :
    purchase.OK Province.actual :=
  ⟨Stagebill.OK.solo (NextDraw.later.relay main), paid main⟩

omit main

/-! ## The pose test in two parts

For broad (ordinary width) probes we don't need an individual pose
check. For one of the extra probes, the dichotomy in `Balcony`
lets us do one of:

* assemble the wake checks of the relay order (only need gliders);
* use darkness even with the high-width perturbations: the point
  would still be in the aperture.
-/

/-- Beyond the ordinary-width probes, retain the paths which
pass the depth-relative test for the relay. -/
abbrev bright : Tabs.Weather (Fin 3) :=
  Passport.broad rate ∪ Tabs.ray '' {a | purchase.Awake a}

theorem aware : purchase.Aware bright := by
  rintro q ⟨h, hn⟩
  obtain ⟨a, ha, rfl⟩ := h.resolve_left hn
  exact ⟨a, ha, rfl⟩

/-- For the other probes we use darkness, with margin.
Mentions the path's skies `v` separately because we test
the cells in those frames. -/
structure Sheltered (v : K → Fin 3 → K) (x : K → K4) : Prop where
  arc : Arc x
  solid : Tabs.Solid Tabs.arc (fun t => vp.base (v t) (x t))
  dark {t y} : t ∈ delta → High (1000 * rate.charge) (y - x t) →
    |hall.level y| ≤ 0.2 * z.dial.Hdiam ∧ z.dial.Admit hall.ann 450 y

theorem split [T.Glide.Early] [NomNow] [NextDraw] [ElemTheory] [T.Fill.Entry] [ArcTheory]
    {q} (hq : q ∈ climate \ broad rate) :
    (q ∈ bright \ broad rate) ∨
      ∃ v x, Sheltered v x ∧ q = Tabs.ray (fun t => (v t, x t)) := by
  have bed := base_valid.bed
  have sig := bed.solid (extra_of hq)
  obtain ⟨a, ⟨u, h, eq⟩, rfl⟩ := extra_of hq
  have arc := (balcony.cart_post h).congr (fun t ht => (eq t ht).symm)
  obtain ⟨lo, hi⟩ := probe_fee (s := z) fresh.seq
  rcases balcony.post h with hit | dark
  · have wk : Wake ahead rate a := by
      have : 0 < L := ld_pos z
      refine ⟨u, h.obs, 6 * L, by positivity, fun t ht =>
        ⟨balcony.band (h.range ht), (eq t ht).symm, ?_,
          (h.ht t ht).mono lo, (hit t ht).mono lo, bed.near _⟩⟩
      karith [(h.range ht).bound]
    left
    refine ⟨.inr ⟨a, ?_, rfl⟩, hq.2⟩
    exact ⟨arc, fun d => by cases d <;> exact sig,
      fun d _ _ _ => by cases d <;> exact wk,
      fun d => by cases d <;> exact fun _ hl hn => (hn (Long.rank hl)).elim⟩
  · right
    refine ⟨fun t => (a t).1, fun t => (a t).2, ⟨arc, sig, ?_⟩, rfl⟩
    intro t y ht hy
    rw [eq t ht] at hy
    exact dark t ht y (hy.mono hi)

/-! ## Gliders in this chamber -/

abbrev glider (j : Year.Color) : Take := ⟨.fly, j, .full, true, ahead⟩

variable [PiecerAll]

structure Active (j : Year.Color) : Prop where
  plays : (glider j).plays
  long : Long (glider j).cell

theorem used {a : Take} {d} (h : purchase.Called d a) :
    ∃ j, Active j ∧ a = glider j := by
  have hb : a.b = ahead := by cases d <;> exact h.eq
  have hc : a.crop = .full := by cases d <;> exact h.crop
  have hs : a.short = true := by cases d <;> exact h.short
  have hl : Long a.cell := by cases d <;> exact h.outer
  have hf : a.role = .fly := Role.rank_injective hl.rank
  rcases a with ⟨_, j, _, _, _⟩
  cases hf; cases hc; cases hs; cases hb
  exact ⟨j, ⟨h.plays, hl⟩, rfl⟩

namespace Active

variable {j : Year.Color} (h : Active j)
include h main

section

variable [Harmony]

theorem stave : vp.stave (glider j).cell = Passport.stave (glider j).stave := by
  refine congrArg Passport.stave (funext fun v => ?_)
  unfold Brochure.stave Ticket.stave
  rw [sectorLong main h.long]
  exact (glider j).press_stave v

theorem band : vp.band (glider j).cell = Passport.band (glider j).band := by
  change Passport.band (ahead.band .full _) = _
  refine congrArg Passport.band (funext fun v => ?_)
  unfold Brochure.band Ticket.band
  rw [sectorLong main h.long]
  exact (glider j).press_band v

end

variable [T.Glide.Early] [NomNow] [NextDraw]

theorem valid : (glider j).Valid Province.actual :=
  ⟨h.plays, 1, advance, NextDraw.later.relay main⟩

variable [Harmony] [Rider] [Cordial] [T.Fill.Entry]

theorem tide [Fly.Erosion] (i : Passport.Sky) (e) :
    Fly.Tide hall.ann z.dial ((Passport.stave (glider j).stave i).wing e) := by
  have u := Fly.Erosion.high (Cordial.ok main) (NextDraw.later.relay main) (i 2)
    (in_stock main h.long) h.long.rank
  apply wind_tide balcony.regular i
  rw [← (glider j).press_stave]
  exact u.tide e

theorem chit [Fly.Erosion] [Fly.Armor.Echo] [ElemTheory] [ArcTheory] :
    Chit (glider j).cell := by
  have ns : ¬ Short (glider j).cell := by
    intro hs
    have q := hs.rank.1
    rw [h.long.rank] at q
    contradiction
  have b := base_valid.bed
  have wake := Fly.Armor.Echo.wake (Cordial.ok main) rfl (h.valid main)
  refine ⟨fun e m hm => ?_, ?_, fun u => (ns u).elim⟩
  · unfold rides Portfolio.ruling
    rw [h.stave main]
    intro made
    have h₁ := (toll_valid z).wide_nonneg
    have h₂ : 1e10 * rate.wide ≤ ζL z := fresh.seq.wide (toll_valid z)
    exact ⟨balcony.shutter hm made (fun i => h.tide main i e),
      .inr ⟨ns, balcony.connector b.near (wake.echo e) made hm h₁ (by karith [h₁, h₂])⟩⟩
  · intro x r u p hr ha a
    rw [h.stave main, h.band main]
    have hf : 1000 * z.dialPrices.Δ ≤ ζ z := by
      karith [Δ_ζA z, ζA_lt_ζ z, ζ_pos z]
    have post := hr.post (g := hall.ann) balcony.four
    refine b.probe hr ha (wake.grip balcony.age ?_ hf (exact_X z x) hr.obs
      (fun t ht => ⟨(post.range ht).bound, balcony.band (post.range ht),
                     post.ht t ht, hr.hx t ht⟩) a)
    exact fun v y hy => NextDraw.later.coat.quiet v (le_trans hy (by
      change 10 * z.dial.Ldiam ≤ 2 * z.dial.Hdiam
      karith [balcony.floor, ld_pos z]))

end Active

/-! ## The dark pose tests

`Gaslamp` gives us tests over all the bright weather. Here is the
extension through the sheltered probes. Keep the same payments
and rolling plans, i.e., the same pledges. Use empty stamps; even
for the lease challenge (posed whenever there's appreciable haze
at a single point of a perturbed path), we won't see this pen.
-/

open Relay.Spark
variable [T.Glide.Early] [NomNow] [NextDraw] [T.Fill.Entry]

omit [PiecerAll] in
theorem cover [ElemTheory] [ArcTheory] {F} (h : Covers bright rate.charge F)
    (more : ∀ v x, Sheltered v x → F v x) :
    Covers climate rate.charge F := by
  intro q hq
  rcases split hq with k | ⟨v, x, hs, rfl⟩
  · exact h q k
  · exact ⟨v, x, more v x hs, rfl⟩

variable [Rider] [Cordial] [Fly.Smock]
include main

theorem charged {a d} (ha : purchase.Called d a) {v x} (s : Sheltered v x) :
    Charged rate.wide false ((a.booth rate).pull v) x (fun _ _ => False) := by
  obtain ⟨j, h, rfl⟩ := used ha
  refine ⟨s.arc, (by intro e; cases e), s.solid, ?_, fun _ _ p => False.elim p.stamp⟩
  intro e y _ near _ t ht c bright pos
  obtain ⟨hl, hm⟩ := s.dark ht (near t ht)
  have ward := Fly.Smock.dark (Cordial.ok main) (h.valid main) rfl e (v t 2) bright.pos
  have eye :
      ((glider j).half e (v t 2)).win.pos c = (wind (v t)).pos (y t) := by
    rw [← pos]
    exact ((wind _).pos_pos_symm _).symm
  rw [eye] at ward
  exact (ward
    ((wind_level balcony.regular _ _).trans_le ((le_abs_self _).trans hl))
    ((wind_admit balcony.regular _).mpr (hm.mono (mon_pos _).le (by karith)))).elim

variable [ElemTheory] [ArcTheory] [Forecast.Ready] [Gaslamp]

theorem lit : purchase.Lit climate := by
  have h := Gaslamp.awake (Cordial.ok main) (ok main) aware
  refine ⟨h.token, ?_, ?_, ?_⟩
  · exact fun ha => cover (h.single ha) (fun _ _ s => ⟨_, _, charged main ha s⟩)
  · intro d a ha
    rcases h.lining ha with e | ⟨cl, hn, rain⟩
    · exact .inl e
    · exact .inr ⟨cl, hn, cover rain (fun _ _ s =>
        .inr ⟨_, charged main ha s, fun _ _ p => False.elim p.stamp⟩)⟩
  · intro _ _ _ _ ha hb versus i
    obtain ⟨B, pay, rain⟩ := h.double ha hb versus i
    exact ⟨B, pay, cover rain (fun _ _ s =>
      ⟨_, _, _, charged main ha s, charged main hb s, fun _ _ _ p => False.elim p.stamp⟩)⟩

/-! ## Conclusion -/

omit main
variable [Producer] [Fly.Erosion] [Fly.Armor.Echo] [Harmony] [T.Disk.Atlas]
variable [Ward] [Warrant] [Geo.Pair] [Geo.Echo]

theorem buy : Grant := by
  apply LongGrant.merge
  by_cases hm : lane = .main
  · have op := Cordial.ok hm
    refine ⟨(Producer.give op (ok hm) (lit hm)).outer false, ?_⟩
    intro l hl
    obtain ⟨a, ha, rfl, _⟩ := Producer.cast (d := false) op (ok hm) hl
    obtain ⟨j, h, rfl⟩ := used ha
    exact h.chit hm
  · exact aside (fun _ => T.Disk.Atlas.rank) hm

omit [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] in
public theorem makeValid [Loom] [Passport.Future] [Rotate.GlassTheory] [Echo.SlideTheory]
    [FrontTheory] [Tabs.Theory] [Pen.Glass.Theory] [Cal.ZoomTheory]
    [Pen.Press] [Pen.Chief] [Studio.RescueTheory] [Studio.CrewTheory] : Valid :=
  criterion buy

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Clip.makeValid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip
