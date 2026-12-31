module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep.Session
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankPersey
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStageContracts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Legacy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Activating renewal sweeps

For the renewal step of ADS `rattach`, here we prove the contracts
for the three sweep schedules in `Concert`. Main inputs:

* `Session`: geometry-to-solver activation and operator comparisons;
* `Light`: clearance for using the exterior solution as starting field;
* the nominations/packets may actually be used;
* starting field on the stationary-twin side;
* Wallet (relay geometry): the zone setup, including
  interference, protection among the two years, relation with polar
  geometry.

`Banner` collects credentials at one packet. This already implies
most of the activation inputs in `Session` (`Banner.fair`) and
gives the sharp motion coverage (`Banner.wind`). The remaining
work is mainly the analysis of starting fields to be used for
the packet. Then we combine these ingredients appropriately,
in particular activating the operator comparisons of the two legs
(current single to double; double to next single).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped KArith

open Ultra ZoomCalc EE.Spot Radial Crew
open Raw (PriceOn)
open Zones hiding Loc radius ray
open Silo Relay
open Marshal
open Harbor Station Ext.Stage Radial.Stage
attribute [local instance] Scenario.calendar
open Calendar (slip dw)

variable [Request] [Design] [Forecast] [Block] [Script]

section

variable [Zoom] [Desk] [Desk.Compact] [Scenario]
variable [Bell] [AlmanacTables]

abbrev beat (p : Packet) := Era.strike p.y.age

variable [Aperture] [Vista] [Grain] [Peaks] [Loom] [Facia] [Keel] [Rider]
variable [Relay.Press] [D.Geo.Widget] [T.Disk.Engine] [Inset]

/-- The credentials in the cases of a sweep. -/
structure Banner (p : Packet) (i : ℤ) : Prop where
  purse (k) : k.Regular → p.Purse k i Province.actual (beat p)

variable {p : Packet} {i : ℤ}

namespace Banner

variable (h : Banner p i)
include h

lemma port : Province.actual.OK := (h.purse .wide ⟨rfl, by decide⟩).province

lemma lane : Scenario.lane = .main := h.port.main

lemma sound : Conditions Scenario.hall := h.port.conditions

lemma stage {k : Case} (r : k.Regular) (s) :
    (p.bill k i s).OK Province.actual := by
  have e := (h.purse k r).cash.ensemble
  cases s
  · exact e.z
  · exact e.y

lemma today : (p.bill .wide i .now).OK Province.actual :=
  h.stage ⟨rfl, by decide⟩ _

lemma hall : p.hall = Scenario.hall := h.today.hall

lemma pos : 0 < p.hall.d := by rw [h.hall]; exact h.sound.coins.d.pos

lemma year : p.y = slip i := h.today.edition.slip

lemma index : i = 0 ∨ i = 1 := h.today.index

lemma tiny : scenario.d ≤ 1e-9 :=
  h.sound.d_le_eta.trans (h.sound.margin (Calendar.run (i := 0) le_rfl)).eta_tiny

lemma card [WageTheory] [Forecast.Ready] : Wage.Card dw p.y := by
  rw [h.year]
  exact WageTheory.card h.lane (Calendar.run (by have := h.index; omega))

lemma wind (k P) (r : k.Regular) (l : ∀ a ∈ levels, k.admits (.face P a)) :
    Wind p dw scenario.slow k P :=
  fun a ha => ((h.purse k r).funds.use (.venue (z := 0) (l a ha) (by simp))).2.1

lemma fixed :
    ∀ v, p.now.lo.ledger v = p.now.lo.ledger 0 :=
  let low := (h.purse .slate ⟨rfl, by decide⟩).lease.2.2 rfl
  low.fixed false

lemma frame [Lock] {k : Case} (r : k.Regular) (s) :
    FrameSetup (p.brochure k s) (rule k (beat p)) := by
  have days := h.stage r s
  have slip_eq : (p.brochure k s).slip = slip (p.yearIndex i s) := days.edition.slip
  have indices : p.yearIndex i s = 0 ∨ p.yearIndex i s = 1 := days.index
  have m := h.sound.margin (Calendar.run (i := p.yearIndex i s) (by omega))
  exact {
    safe := Lock.frame h.port days
    tick := fun v u t strike => brochure_tick (h.purse k r).cash.toStill s v u t fun j =>
      by simpa only [rule, ite_eq_left j] using strike
    pos := by rw [slip_eq]; exact m.X_pos
    price := by rw [slip_eq]; exact m.X_exact }

lemma fair [Lock] [Relay.Meridian] [Relay.Range] : Fair p dw scenario.slow (beat p) := by
  have hi := h.purse .wide ⟨rfl, by decide⟩
  have lo := h.purse .low ⟨rfl, by decide⟩
  have top := Relay.Range.high h.port hi.cash.ensemble (hi.lease.2.1 rfl)
  have bot := Relay.Range.low h.port lo.cash.ensemble (lo.lease.2.2 rfl)
  have toll {k : Case} {P} (r : k.Regular) (shines : (stub p dw k).Shines scenario.slow P)
      (ranks : ∀ j, k.hasRank j → 3 ≤ j ∧ Wallet.used P j) :
      Toll p dw scenario.slow (beat p) k P :=
    let purse := h.purse k r
    { lane s := congrArg _ (h.stage r s).hall |>.trans h.lane
      night := r.1
      ranks := ranks
      pos := h.pos
      solo := purse.cash.solo
      setup := h.frame r
      shines := shines
      sealed' := Relay.Meridian.sealed h.port purse.cash.ensemble
      license := purse.license }
  refine {
    high := top
    low := bot
    A := toll ⟨rfl, by decide⟩ top.wide ?_
    B := toll ⟨rfl, by decide⟩ top.hi ?_
    C := toll ⟨rfl, by decide⟩ bot.lo ?_
    small := toll ⟨rfl, by decide⟩ bot.lo ?_
    slate := (h.purse .slate ⟨rfl, by decide⟩).license }
  all_goals unfold Wallet.used; decide

end Banner
end

open AxK CapStage

/-! ## Starting fields: key estimates -/

section
variable [Zoom]

omit [Script] [Block] in
lemma bull_mem {p : Packet} {x : Pin} (hx : x ∈ bull p) :
    |srad x.2 - 3| ≤ 0.30 ∧ p.hall.off x.2 ≤ 0.2 := by
  have h : |srad x.2 - 3| * 4 - 1 ≤ 0.2 ∧ p.hall.off x.2 ≤ 0.2 := max_le_iff.mp hx
  exact ⟨by karith [h.1], h.2⟩

omit [Script]

variable [Grain] [Peaks] [Loom] [Facia]
variable [Relay.Press] [D.Geo.Widget] [T.Disk.Engine] [Inset]

namespace Fair

variable {p : Packet} {cost : ℝ} {μ : K} {τ : K → K → Prop}
variable (f : Fair p cost μ τ)
include f

lemma lower {x : Pin} (hx : x ∈ (lowGate p cost μ).zone 10) :
    x.2 ∈ p.now.lo.twin x.1 7 :=
  (f.C.sealed'.shore x.1).lower hx

variable (fixed : ∀ v, p.now.lo.ledger v = p.now.lo.ledger 0)
include fixed

lemma treat {x : Pin} (hx : x ∈ (lowGate p cost μ).zone 10 ∩ bull p) {t} (ht : 7 ≤ t) :
    x.2 ∈ p.now.lo.treat 0 t := by
  have m : x.2 ∈ p.now.lo.treat x.1 7 :=
    (f.C.sealed'.shore x.1).renewal (by norm_num [Wallet.bids])
      ⟨f.lower hx.1, (bull_mem hx.2).2⟩
  rw [Brochure.treat, fixed x.1] at m
  exact capped.mono m ht

/-- Sharp probe regularity from station.

The lower probes move in the chamber used for call tests on
the stationary solution. This is needed for the inaugural year:
the global rates are expensive there but the `basement` probes
are sharp. For later years we can already use global rates.
-/
lemma watches {g : Cloth K} {w : ℝ} (warm : Warm w (calls p.now.lo) g)
    (today : p.y.age = 0 → Wage.basement ≤ Wage.lower cost p.y)
    (later : p.y.age ≠ 0 → w ≤ Wage.lower cost p.y) :
    On ((lowGate p cost μ).probes 10) (field g) := by
  rintro a (⟨arc, pocket, moves⟩ | wind)
  swap
  · cases wind.2.1.2.1
  by_cases z : p.y.age = 0
  · apply warm.watches
    rw [calls, ite_eq_left (show p.now.lo.slip.age = 0 from z)]
    have twin := f.lower pocket.1
    rw [Brochure.twin, Brochure.atlas, fixed (a 0).1] at twin
    exact ⟨arc, ⟨capped.mono pocket.2.1 (by norm_num),
        capped.mono (f.low.polar _ pocket) (by norm_num), capped.mono twin (by norm_num)⟩,
      fun t ht => ⟨(moves t ht).1.1.mono (today z), (moves t ht).1.2.mono (today z)⟩⟩
  · exact warm.hol _ arc.snd fun t ht => (moves t ht).1.1.snd.mono (later z)

end Fair
end

section
variable [Zoom]
omit [Script]

structure Funded (fee : ℝ) (y : Slip) (w : ℝ) : Prop where
  width : w ≤ y.year.sweepWidth
  today : y.age = 0 → Wage.basement ≤ Wage.lower fee y
  later : y.age ≠ 0 → w ≤ Wage.lower fee y

def fund (y : Slip) : ℝ :=
  2 * (if y.age = 0 then y.x * c 75 else y.old * c 77.5)

lemma funded {y : Slip} {cost w : ℝ} (hc : Wage.Card cost y)
    (hw : w = tankWidth y ∨ w = fund y) : Funded cost y w := by
  have hw' : w ≤ fund y := by
    rcases hw with rfl | rfl
    · unfold tankWidth fund
      split
      · eprice [y.year.pos]
      · eprice [hc.old_pos]
    · exact le_rfl
  have z : Wage.Credits cost y y := ⟨hc, hc, .inl rfl⟩
  refine ⟨hw'.trans ?_, fun e => (z.age e).2.2.2.2.2.1, fun e => hw'.trans ?_⟩
  · unfold fund
    split
    · eprice [y.year.pos]
    · eprice [hc.old_pos, hc.old_mul]
  · rw [fund, Wage.lower, ite_eq_right e, ite_eq_right e]
    exact le_trans (by eprice [hc.old_pos]) (le_max_right _ _)

end

section
variable [Zoom]

omit [Request] [Design] [Forecast] [Block] [Script] in
lemma drift_pin {V g e} (h : Drift V g e) : Drift V (fun _ => g 0) e := by
  intro n hn x v _ hs i k
  have a := h n hn (0, x.2) (fun i => (0, (v i).2)) (by simp) hs i k
  rw [← iterZ_change (P := fun z => (0, z.2)) (v := v) (by intros; simp)] at a
  exact a

variable [Desk] [Desk.Compact] [Scenario]

lemma light_price {N : ℕ} (hn : (12 : ℝ) ≤ N) (hp : 0 < scenario.d)
    (ht : scenario.d ≤ 1e-9) :
    |scenario.d ^ N| ≤ 1e-101 := by
  rw [abs_of_pos (pow_pos hp _)]
  exact le_trans
    ((pow_le_pow_of_le_one hp.le (ht.trans (by norm_num)) (by exact_mod_cast hn : 12 ≤ N)).trans
      (pow_le_pow_left₀ hp.le ht 12)) (by norm_num)

variable [Vista]

/-- Secular drift criterion; we use literal size for balance and just prices
for low-order derivative bounds. -/
lemma quiet [T.Bridge.Outlook] [T.Bridge.Survey] [ArcTheory] [GenericAPI.SizeTheory]
    [Sweep.Theory] (main : Scenario.lane = .main)
    {F : Face} (scale : Wage.sp dw ≤ F.frame.T) {g : K → Cloth K} {w : ℝ}
    (hg : UniformZ w (Function.uncurry g))
    {e} (dr : Drift Scenario.venue g e) (h : |e| ≤ 1e-101) :
    (∀ x, balanced (Function.uncurry g x)) ∧ ∀ v, Gentle F 10 v (g v) := by
  refine ⟨?_, gentle main scale hg dr (Price.one.of_abs_le (h.trans (by norm_num)))⟩
  intro x
  apply balanced_of_close (T.Bridge.Survey.view.firm.wholes x.2)
  intro i j
  have a := dr 0 (by decide) x 0 (by simp) (by simp) i j
  rw [iterZ_zero] at a
  exact a.trans ((le_abs_self _).trans h)

end

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

open Stage.Scenario (point ground)

lemma spin_read [Vista] [Backdrop] : Reads ground.a point.ground.a :=
  Moderate.reads (moderate_iff.mpr ⟨0, Ev.of_forall (by
    intro
    rw [stepR_zero]
    let : UIdx := Scenario.world
    exact abs_holeSpin_lt_one.le)⟩)

lemma spin_small [Vista] [Backdrop] : |ground.a| ≤ scenario.d :=
  spin_read.abs.le Calendar.scale_read (Ev.of_forall (by
    intro
    let : UIdx := Scenario.world
    change |holeSpin| ≤ d
    rw [abs_of_pos holeSpin_pos]
    apply le_trans (holeSpin_lt_photonWidth.trans photonWidth_lt_ridgeRatio).le
    rw [ridgeRatio]
    exact Real.rpow_le_self_of_le_one d_pos.le d_lt_one.le (by eprice [])))

variable [Bell] [AlmanacTables]

lemma passes : (slip 0).SendsTo (slip 1) :=
  Calendar.sendsTo (Calendar.run le_rfl)

lemma next_menu : (slip 0).page.Next (slip 1).page := by
  rw [← passes.page]
  exact (Calendar.cut (Calendar.run zero_le_one)).page

lemma years_grow : (slip 0).year.x ≤ (slip 1).year.x := by
  rw [show (slip 1).year.x = (slip 0).year.f from passes.x]
  eprice [(slip 0).year.pos]

/-- The two possible placements in spectator. -/
lemma posited [Vista] [Morn] [Shed] (l : Sun.Usable) {g : K → Cloth K}
    (shape : g = Scenario.sun ∨ g = fun _ => Scenario.sun 0) :
    UniformZ (slip 0).x (Function.uncurry g) ∧
    Drift Scenario.venue g (scenario.d ^ s 798) ∧
    ∃ A : K → K, ((∀ v, A v = 0) ∨ ∀ v, A v = v / scenario.slow) ∧
      ∀ v, ∃ w, A v = Scenario.advance w ∧ g v = Scenario.sun w := by
  have broad := l.width.mono' l.budget
  rcases shape with rfl | rfl
  · refine ⟨broad, l.drift, Scenario.advance, ?_, fun v => ⟨v, rfl, rfl⟩⟩
    by_cases e : (slip 0).age = 0
    · exact Or.inr fun _ => ite_eq_left e
    · exact Or.inl fun _ => ite_eq_right e
  · exact ⟨(broad.fix_fst 0).pre_snd, drift_pin l.drift, fun _ => 0, Or.inl (fun _ => rfl),
      fun _ => ⟨0, Scenario.advance_zero.symm, rfl⟩⟩

end

/-! ## The two sources of the solve -/

variable [Bell] [AlmanacTables] [Vista] [Morn] [Shed]
variable [Aperture] [Grain] [Peaks] [Loom] [Facia] [Keel] [Rider]
variable [Relay.Press] [D.Geo.Widget] [T.Disk.Engine] [Inset]

open Stage.Scenario (ground)

section

variable [Zoom] [Desk] [Desk.Compact] [Scenario]
variable {p : Packet} {i : ℤ} (h : Banner p i)
variable (f : Fair p dw scenario.slow (beat p))
include h f

omit [Morn] [Shed] in
lemma Banner.windward [WageTheory] [Forecast.Ready] :
    Windward p.now.hi p.next.hi p.pair where
  ok := f.A.shines.ok
  pocket := fun _ hx => f.A.shines.target _ hx
  card := h.card
  hd := congrArg Hall.d h.hall
  hs := congrArg Hall.s h.hall
  profile := (f.A.setup .now).safe.peak
  clear x hx := by
    have hr := (bull_mem hx.2).1
    have large : 2 ≤ Hall.radius x.2 := by change 2 ≤ srad x.2; karith [(abs_le.mp hr).1]
    have dir : x.2 3 / Hall.radius x.2 = sdir x.2 2 := by
      change _ = (Hall.radius x.2)⁻¹ * x.2 3
      rw [div_eq_mul_inv, mul_comm]
    rw [Wallet.peak, max_eq_right large, dir]
    exact ((f.A.sealed'.shore x.1).wide hx.1).2.1

variable [WageTheory] [Forecast.Ready] [Sweep.Theory]
variable [T.Bridge.Outlook] [T.Bridge.Survey] [ArcTheory] [GenericAPI.SizeTheory]

/-- The lower background has been prepared, including the
stationary-operator credit and regularity needed from station. -/
def Fuel [Pen.Press] [Pen.Chief] (p : Packet) (g : Cloth K) : Prop :=
  Drift Scenario.venue (fun _ => g) (scenario.d ^ s 799) ∧
  ∃ t r w debt,
    Stationed ((p.docket .slate).office 0) (p.now.lo.treat 0 t) r w debt (calls p.now.lo) g ∧
    7 ≤ t ∧ 0.30 ≤ r ∧ loan p ≤ debt ∧ (w = tankWidth p.y ∨ w = fund p.y)

omit [Morn] [Shed] in
lemma Banner.tanked [Pen.Press] [Pen.Chief] {g} (x : Fuel p g) :
    Style p.y.year (cadence fun _ _ => True) (lowGate p dw scenario.slow) 10 (field g) ∧
    Price p.y.year.crewRadius (field g - Function.uncurry p.tank) ∧
    PriceOn ((lowGate p dw scenario.slow).zone 10 ∩ bull p) (loan p)
      (((p.docket .slate).office 0).eff (field g)) := by
  obtain ⟨dr, _, _, _, _, a, ht, hr, pay, hw⟩ := x
  have grant := funded h.card hw
  have kine := quiet h.lane f.C.shines.ok.pace a.warm.toUniformZ.pre_snd dr
    (light_price (by eprice []) h.sound.coins.d.pos h.tiny)
  refine ⟨{
    width := (a.warm.toUniformZ.mono' grant.width).pre_snd
    symm := a.standing.symm
    coercive := kine.1
    invariant := cadence_invariant.mpr fun _ t _ _ x => (a.warm.toric x).time t
    probe := f.watches h.fixed a.warm grant.today grant.later
    gentle := kine.2
  }, a.standing.close, fun x hx =>
    (a.earns x.2 (f.treat h.fixed hx ht) ((bull_mem hx.2).1.trans hr) x.1).mono pay⟩

variable [Peaks.OK] [Ledge.clearance.Read] [AxK.Theory] [Cal.ZoomTheory] [FaceTheory]
variable [Harbor.Legacy] [Harbor.Stable] [SunTheory]

/-- The upper background is the sunlight field
(possibly freezing the spectator). -/
abbrev Rays (p : Packet) := p.sun = Scenario.sun ∨ p.sun = fun _ => Scenario.sun 0

lemma Banner.solar (r : Rays p) :
    Style p.y.year (cadence (beat p)) (highGate p dw scenario.slow .wide) 10 (sun p) ∧
    PriceOn ((highGate p dw scenario.slow .wide).zone 10 ∩ bull p)
      (loan p) (vacuum p.lam (sun p)) := by
  obtain ⟨wide, dr, A, clock, view⟩ := posited (SunTheory.main h.lane) r
  have kine := quiet h.lane f.A.shines.ok.pace wide dr
    (light_price (by eprice []) h.sound.coins.d.pos h.tiny)
  have cash := (h.purse .wide ⟨rfl, by decide⟩).cash
  have symm : symmetric (sun p) := cash.fit.symm
  have safe := Harbor.Stable.safe h.lane
  have slow : 0 < scenario.slow := lt_of_lt_of_le
    (div_pos h.sound.coins.m.pos (by norm_num)) safe.slow_mem.1
  have lit : Lit (sun p) A := {
    whole := fun x => kine.1 x _ (symm x) (by simp)
    safe := safe
    slow := slow.ne'
    clock := clock
    view := view
    tiny := h.tiny.trans (by norm_num) }
  have beacon := (h.windward f).opens lit
  have broad : (slip 0).x ≤ p.y.year.sweepWidth := by
    refine le_trans (b := p.y.year.x) ?_ (by eprice [p.y.year.pos])
    rw [h.year]
    rcases h.index with rfl | rfl
    · exact le_rfl
    · exact years_grow
  refine ⟨{
    width := wide.mono' broad
    symm := symm
    coercive := kine.1
    invariant := cadence_invariant.mpr (cash.pivot_time rfl)
    probe := beacon.probe
    gentle := kine.2
  }, ?_⟩
  intro x hx
  rw [show p.lam = -3 * scenario.m ^ 2 from congrArg Hall.lam h.hall, beacon.accurate x hx]
  exact Price.zero

variable [Backdrop] [Pen.Press] [Pen.Chief]
variable [Relay.Range] [Relay.Meridian] [Lock]

omit f in
lemma Banner.tuned (r : Rays p) {g} (x : Fuel p g) (years : p.pair = true → Goes p) :
    Tuned p dw scenario.slow ground.a (beat p) g := by
  obtain ⟨light, free⟩ := h.solar h.fair r
  obtain ⟨holds, fuel, debt⟩ := h.tanked h.fair x
  exact {
    fair := h.fair
    years := years
    small := spin_small.trans (h.tiny.trans (by norm_num))
    light := light
    zenith := free
    holds := holds
    fuel := fuel
    debt := debt
    A := h.wind _ _ ⟨rfl, by decide⟩ (fun _ e => e)
    B := h.wind _ _ ⟨rfl, by decide⟩ (fun _ e => e)
    C := h.wind _ _ ⟨rfl, by decide⟩ (fun _ e => e) }

end

/-! ## Rendering against pictures -/

variable [Backdrop] [Pen.Press] [Pen.Chief]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]
variable [Brief] [DawnStock] [Ell.Respond] [Marshal.Display]
variable [Crew.Theory] [Muffle.Theory]
variable [Relay.Range] [Relay.Meridian] [Lock]

lemma Banner.prints {p : Packet} {i : ℤ} (h : Banner p i)
    (solo : ¬p.pair) (late : p.y.age ≠ 0)
    {u : Hy Input} {t s : Hy Bus} {g}
    (a : Reads ground.a u.ground.a)
    (l : ModelsOn (p.sun 0) u.sun Set.univ)
    (w : ModelsOn g (u.twinMist s) Set.univ)
    (pic : p.Picture u t s) :
    (run p g).Prints 0 (openDay u t s) := by
  have fixed (v) : beat p v 0 := by
    rw [beat, Era.strike, ite_eq_right late]
    exact ⟨0, IntK.zero, Or.inl (by simp)⟩
  have date : p.y.toAlmanac.Link u.almanac := by
    have raw : p.y.toAlmanac.Link p.now.print.year := h.today.edition.date
    have eq : (fun [_u : UIdx] => p.now.print.year) = fun [_u : UIdx] => u.almanac := by
      funext _
      rw [pic.print]
      rfl
    rw [eq] at raw
    exact raw
  exact h.fair.prints solo fixed date.page date.X a l w pic.print pic.hi pic.lo
    (pic.link ⟨rfl, by decide⟩) (pic.link ⟨rfl, by decide⟩) (pic.link ⟨rfl, by decide⟩)

end

/-! ## Activation -/

variable [RSky.Lamp] [DawnStock] [Ell.KRespond] [Cast]
open Stage.Scenario (lane twinMist newMist point)

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main)

include hl
section
omit [Pen.Press] [Pen.Chief]

lemma banner_next [NomNext] [NewStock] [TomorrowBank] : Banner tomorrowPacket 1 :=
  ⟨fun _ r => TomorrowBank.purse hl r⟩

variable [T.Glide.Early] [NomNow]

lemma banner_today [StampBank] : Banner singlePacket 0 :=
  ⟨fun _ r => StampBank.purse hl r⟩

variable [NomNext]

lemma banner_double [TripBank] : Banner doublePacket 0 :=
  ⟨fun _ r => TripBank.purse hl (.inl r)⟩

omit hl [Grain] [Peaks] [Loom] [Facia] [Keel] [Rider]
omit [Relay.Press] [D.Geo.Widget] [T.Disk.Engine] [Inset]

lemma set_sail : Start singlePacket doublePacket where
  solo := rfl
  now := rfl
  pair := rfl
  next := next_menu
  year := passes.x

lemma return_home [NewStock] : End doublePacket tomorrowPacket where
  toGoes := set_sail.toGoes
  solo := rfl
  pin := rfl
  hall := rfl

end

section
omit [Peaks] [Keel] [Rider]
variable [Ell.Respond]

lemma fuel_today [T.Glide.Early] [NomNow] [DawnProgram] [BoxOffice] [Trunk] :
    Fuel singlePacket twinMist :=
  ⟨(BoxOffice.ticket hl).twinReel.drift, _, _, _, _, Trunk.showing hl, by norm_num, by norm_num, by
    change 50 * (slip 0).year.farPay ≤ 100 * (slip 0).year.farPay
    eprice [(slip 0).year.pos], .inl rfl⟩

variable [NomNext] [NewStock] [Programmer] [Screening]

lemma fuel_double [T.Glide.Early] [NomNow] [Noontime] : Fuel doublePacket newMist :=
  ⟨(Screening.reel hl).drift, _, _, _, _, Noontime.showing hl, by norm_num, by norm_num, by
    change 50 * (1000 * (slip 1).year.farPay) ≤ 10 ^ 6 * (slip 1).year.farPay
    eprice [(slip 1).year.pos], .inr rfl⟩

lemma fuel_next [CapStage.Wrap] : Fuel tomorrowPacket newMist := by
  have warm := CapStage.Wrap.showing hl
  have e : calls tomorrowPacket.now.lo = ∅ := ite_eq_right passes.age_ne_zero
  rw [← e] at warm
  exact ⟨(Screening.reel hl).drift, _, _, _, _, warm, by norm_num, by norm_num, by
    change 50 * (slip 1).year.farPay ≤ 300 * (slip 1).year.farPay
    eprice [(slip 1).year.pos], .inl rfl⟩

end
end

variable [Relay.Range] [Relay.Meridian] [Lock]

section
variable [T.Glide.Early] [NomNow] [NomNext] [NewStock]
variable [StampBank] [TripBank]
variable [Stave.Theory] [CouponTheory]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

lemma leg_one [Noontime] (hl : lane = .main) (v) :
    solo.Meets pair v ∧ Passbook singlePacket doublePacket pair v :=
  (banner_today hl).fair.start (banner_double hl).fair set_sail v rfl rfl
    ((Noontime.close hl).sub_symm.mono (by
      change 20 * (slip 0).year.farPay ≤ 39 * (slip 0).year.farPay
      eprice [(slip 0).year.pos]))

lemma leg_two [FaceTheory] [TomorrowBank] (hl : lane = .main) :
    pair.Meets encore 0 ∧ Passbook doublePacket tomorrowPacket encore 0 :=
  (banner_double hl).fair.advance (banner_next hl).fair (banner_today hl).fair
    set_sail return_home rfl rfl

end

variable [Ell.Respond] [SunTheory] [Crew.Theory] [Muffle.Theory]
attribute [local instance] makeBroadside

public theorem export_next [NomNext] [NewStock] [Written] [Brief] [Marshal.Display]
    [TomorrowBank] [Supper] [Station.After] : Export where
  prints hl :=
    (banner_next hl).prints (by simp [tomorrowPacket]) passes.age_ne_zero
      spin_read (SunTheory.main hl).models (Station.After.shows hl).twin (Supper.picture hl)

variable [WageTheory] [Forecast.Ready] [Sweep.Theory]
variable [T.Bridge.Outlook] [T.Bridge.Survey]
variable [Peaks.OK] [Ledge.clearance.Read] [AxK.Theory] [FaceTheory]
variable [Harbor.Legacy] [Harbor.Stable] [GenericTheory]
variable [Marshal.Theory] [Stave.Theory] [CouponTheory]
variable [T.Glide.Early] [NomNow] [StampBank]
variable [ArcTheory] [Cal.ZoomTheory]

public theorem activate_today [Brief] [Marshal.Display] [DawnProgram]
    [Trunk] [BoxOffice] [Curtain] : Round where
  good hl :=
    ((banner_today hl).tuned (.inl rfl) (fuel_today hl) (by simp [singlePacket])).good
  play hl := (banner_today hl).fair.play
  duel hl hy := (banner_today hl).fair.duel rfl hy
  prints hl hy :=
    (banner_today hl).prints (by simp [singlePacket]) hy
      spin_read (SunTheory.main hl).models (BoxOffice.ticket hl).twinReel.models
      (Curtain.picture hl hy)

variable [NomNext] [NewStock] [Programmer] [Screening] [TripBank]

public theorem activate_double [Noontime] : Trip where
  good hl :=
    ((banner_double hl).tuned (.inl rfl) (fuel_double hl) (fun _ => set_sail.toGoes)).good
  play hl := (banner_double hl).fair.play
  meets hl v := (leg_one hl v).1
  pass hl v := (leg_one hl v).2

public theorem activate_next [TomorrowBank] [CapStage.Wrap] : Follow where
  good hl :=
    ((banner_next hl).tuned (.inr rfl) (fuel_next hl) (by simp [tomorrowPacket])).good
  play hl := (banner_next hl).fair.play
  meets hl := (leg_two hl).1
  pass hl := (leg_two hl).2

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Sweep.activate_today
  SmoothBranching.ADS.Ext.Room.Sweep.activate_double
  SmoothBranching.ADS.Ext.Room.Sweep.activate_next
  SmoothBranching.ADS.Ext.Room.Sweep.export_next

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep
