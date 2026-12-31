module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era.Backlot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Identity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Vault
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Wake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Balcony
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick

/-!
# Qualifying earlier operators and opening the era

ADS `dann`. Apply the criteria in `Backlot` for hiring both booths in a
step. This includes bills even for the longer chords on the side run.
We get the main and side operators of `Radios` with their credentials
(`Permit`).

Then docket the era: assign an axial office for the main radio. All
transition G and E chambers in the axial calculation use this one
earlier oracle as input (including the toggle choices on the short
layers).

Useful landmarks:

* `lining`: the annual coat plus a stronger central agreement for
  the incoming dial — need exact geometry on the halo,
  not just on the inner credential zone;
* `roomy`: fee check here only for rank 4 (0-based) —
  not planning to use a whole year at these rates;
* `rested`: the geometry for these glider cells has quiet echo and
  probe properties (`Relay.Fly.Armor.Wake`);
* `approved`: put together the admission, with rank check for
  private arenas instead of needing these glider properties there;
* `start`: credentials for the axial binder (atlas preambles, exact
  vacuum in the halo, and the legacy).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc Silo Silo.Passport Stage
variable [Request] [Design] [Forecast] [Block]
  [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script] [RSky.Lamp] [Cast]
  [NomNext]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

/-- Backlot: issue for the current year; brochure for the next.
No short masts here. -/
public def studioLot [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Backlot :=
  ⟨nowTicket.filmIssue, ahead, false⟩

section

variable [Geo.Widget] [Relay.Press] [Relay.Head] [T.Disk.Engine] [Pen.Press] [Pen.Chief]

@[instance_reducible, expose]
public def radios : Radios where
  main := studioLot.here.oracle studioLot.i studioLot.n
  setback := studioLot.there.setback studioLot.i studioLot.n
  dawn := studioLot.there.dawn studioLot.i studioLot.n

end

variable [NomNow] [NextDraw]

section

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Work on the slightly larger halo needed for the legacy. -/
theorem lining [TrayBed] [Warden.Next] [ElemTheory] :
    Lining advance (base ahead.nom) Scenario.hall.ann {x | halo studioLot.i x} := by
  have v := NextDraw.later
  have s : (y).SendsTo z := Calendar.sendsTo Calendar.today
  have d : (z).dial = (y).nextDial :=
    congrArg _ ((y).dialPrices_step _ s.age_ne_zero s.page s.old s.x)
  have bound {x} (hx : halo studioLot.i x) :
      |Scenario.hall.level x| ≤ 20 * (z).dial.Hdiam := by
    rw [d, show (20 : K) = 2 * 10 by norm_num, mul_assoc]
    exact hx.two_mul (mul_nonneg (by norm_num) (y).nextScale.Hdiam_pos.le)
  refine Lining.sky v.coat.minWidth v.coat.width v.coat.far v.coat.healthy v.fresh.regular
    (fun _ hx => central_tube v.fresh.regular
      ((bound hx).trans (central_gt v.fresh (Price.ofNat 20)).le)) ?_
  intro x hx u he a
  apply Warden.Next.near
  rw [show Scenario.hall.level u = _ from he, ← s.oldX]
  exact (bound hx).trans (H_near s.age_ne_zero v.fresh.seq.old_pos rfl (Price.ofNat 20))

theorem setup [TrayBed] [Warden.Next] [ElemTheory]
    [Geo.Widget] [Relay.Press] [T.Disk.Engine]
    [Forecast.Ready] [T.Glide.Safe] [FrontTheory] :
    studioLot.Base where
  step := Calendar.sendsTo Calendar.today
  floor := {
    steps := ⟨(Calendar.sendsTo Calendar.today).x, Desk.menu_next 0⟩
    issue := credible_now
    hall := rfl
    lambda := FrontTheory.conditions.coins.lam.price.mono (mul_nonneg
      (mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)) zero_le_two)
    wide := lining.uniform
    healthy := lining.healthy
    quiet a _ := lining.quiet a }

omit [NomNow] [NextDraw] in
theorem roomy [Forecast.Ready] (h : Scenario.lane = .main) :
    Relay.Roomy studioLot.rate 1 (z) advance .full 4 := by
  have s : (y).SendsTo z := Calendar.sendsTo Calendar.today
  have u := Calendar.tailored h (i := 1) (Calendar.run (by decide))
  refine ⟨?_, fun _ => ?_, fun e => absurd e (by decide), 1, .inr rfl, ?_, .inl rfl⟩
  · change _ ≤ (y).f * c 70
    unfold advance
    eprice [u.finer_old, s.old, dw_mul h Calendar.today]
  · change _ ≤ (y).f * c 70
    dsimp only [Relay.rimFee]
    eprice [s.x]
  · change (y).f * c 70 ≤ (z).x * c 99
    eprice [s.x]

end

open Relay

variable [Geo.Widget] [Press] [Head] [T.Disk.Engine] [PiecerAll] [Harmony] [Rider]
  [Cordial] [Fly.Armor.Echo]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem rested (lane : studioLot.lane = .main)
    (j) (hj : j ∈ studioLot.lot.outer) :
    studioLot.Rest j := by
  obtain ⟨⟨role, color, crop, short, b⟩, plays, rfl, rfl, rfl, rfl⟩ :=
    take_exists studioLot.n .full studioLot.short (Backlot.in_stock lane hj)
  let a : Take := ⟨role, color, .full, studioLot.short, studioLot.n⟩
  have wake : Fly.Armor.Wake a :=
    Fly.Armor.Echo.wake (Cordial.ok lane) (Role.rank_injective (Backlot.layer hj))
      ⟨plays, _, _, NextDraw.later.relay lane⟩
  have sec := sector_relay.mpr ⟨(mem_outer.mp hj).2, lane⟩
  have st : studioLot.n.stave .full a.cell = a.stave := by
    funext v; rw [Brochure.stave, Ticket.stave, sec]; exact a.press_stave v
  have bw : studioLot.n.band .full a.cell = a.band := by
    funext v; rw [Brochure.band, Ticket.band, sec]; exact a.press_band v
  have glass v : studioLot.glass a.cell v = Fly.Armor.glass a v := by
    rw [Fly.Armor.glass, ← st, ← bw]
    rfl
  constructor
  · intro e
    have h := wake.echo e
    rw [← st] at h
    exact h
  · rw [funext glass]
    exact wake.still

end

variable [Forecast.Ready] [TrayBed] [Warden.Next] [T.Glide.Safe] [FrontTheory]
  [Geo.Ward] [Geo.Warrant] [G.Fares] [ArcTheory] [ElemTheory] [Geo.Pair]
  [Loom] [Future] [Geo.Wind] [Geo.StaffTheory] [Pen.Glass.Theory] [Rotate.GlassTheory]
  [Relay.Treaty] [Geo.Echo.FlowTheory] [T.Disk.Atlas]

theorem approved [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : studioLot.Approved := by
  obtain ⟨wire⟩ := NextDraw.later.fresh.wiring
  apply studioLot.hiring setup wire Future.get
  by_cases h : studioLot.lane = .main
  · exact setup.balcony h (Cordial.ok h) (NextDraw.later.relay h) (roomy h) (rested h)
  · exact Backlot.private_lane h (fun _ => T.Disk.Atlas.rank)

attribute [local instance] radios

public theorem permit [Pen.Press] [Pen.Chief]
    [HullTheory] [TransferTheory] [FilterTheory] [Geo.Echo.SlideTheory] [Tabs.Theory]
    [Crown.CupTheory] [Crown.Theory] [Rotate.CrownTheory] [Score.Theory] [RawTheory]
    [Invoice.Theory] [Warden.RepairTheory] [Stave.Theory] [RawTune]
    [Invoice.Guarantee] [DSL.ChartTheory] : Permit where
  legacy := approved.legacy
  decoded := approved.commission.decoded
  side := approved.charter.side _
  healthy a x := by
    change Healthy (fun i j => (KC.ofK (floorplan studioLot.n a x i j)).re)
    simpa only [KC.ofK_re] using approved.floor.healthy a x
  holds _ i hi e :=
    let ⟨t, early, hold⟩ := approved.holds i hi e
    ⟨t, early, hold _⟩

end

/-!
## Assigning the axial office

We're now in position to fulfill the prerequisites of the axial
binder. Assign the office it provides; we keep definitional control
of its oracle.
-/

section

open ZoomCalc Silo Silo.Passport Stage E E.Engine
variable [Request] [Design] [Forecast] [Block]
  [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script] [RSky.Lamp] [Cast]
  [NomNext] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
  [Radios] [Permit]

attribute [local instance] Scenario.calendar

variable [E.Touch.Battery] [Place.WindowOK] [Forecast.Ready] [FrontTheory] [T.Glide.Safe]
  [T.Fill.Entry] [Cal.ZoomTheory]

public theorem start [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Prerequisites manifest sequel Radios.main where
  legacy := Permit.legacy
  credible := credible_now
  ready := (Place.WindowOK.holds Calendar.today).1
  touched := (Place.WindowOK.holds Calendar.today).2
  page := Desk.menu_next 0
  x := (Calendar.sendsTo Calendar.today).x
  vac X hx := by
    apply Clip.nominal_vacuum Calendar.today
    have p := (Calendar.slip 0).nextScale.Hdiam_pos.le
    exact (hx.two_mul (mul_nonneg (by norm_num) p)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) p)
  price X hx := by
    have hy := (Permit.healthy 0 X).price
    simpa only [Permit.legacy.venue_exact _ _ hx, KC.ofK_re] using hy
  time_low := (Calendar.timing Calendar.today).inherited_low
  slow_price := (Calendar.timing Calendar.today).slow_price

open E.Place E.Engine.Aurora E.Elastic E.Elastic.Symbol G.Head
variable [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
  [Size] [Charter] [Binder]

@[instance_reducible, expose]
public def network : Network where
  locale := (Binder.get start).choose

attribute [local instance] network

public theorem docket : Docket where
  honest := by
    intro _ _ _ _ _
    have h := (Binder.get start).choose_spec
    have eq : Network.locale.oracle = Radios.main := h.2
    rw [embassy, ← eq]
    exact h.1

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Campaign.Era.radios
  SmoothBranching.ADS.Ext.D.Campaign.Era.permit
  SmoothBranching.ADS.Ext.D.Campaign.Era.network
  SmoothBranching.ADS.Ext.D.Campaign.Era.docket

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era
