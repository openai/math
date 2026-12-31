module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Brokerage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Tracks.Floats
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Crosswalk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Spool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsPower
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideEcho
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Sextant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.BasinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare.Report
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bridgehead
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.Scenario
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick

/-!
# Activation license in the actual years

Hinge between the compact WKB construction and its geometry.
Building on the mixed annual licenses (provided for in Bilateral),
we verify reach, coverage and angular clearance for activation.
This uses:

* short-chord geometry, including sufficient aperture even in
  this near-glancing region;
* layout protection and launch planning from the relay or disk
  construction;
* incidence plan from the relay.

In particular we verify the movement protection between years
and quiet reservations even with this planning. Gives the package
in `Cover`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section

open Ultra ZoomCalc Stage Desk Calendar D.Geo Tracks

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
attribute [local instance] Scenario.calendar

local notation "y" => slip 0

section
variable [RSky.Lamp] [Cast] [NomNow]

@[expose, instance_reducible]
public def still [Widget] [Relay.Press] [T.Disk.Engine] [Relay.Loom] : Still where
  calm := refuge current
end

variable [Zoom] [Desk] [Compact] [Scenario]

variable [RSky.Lamp] [Cast] [Hand] [NomNow]

theorem quarter : current.vintage.slip.annulusFee ≤ mapWidth current / 4 := by
  change (y).annulusFee ≤ (y).x * c 90 / 4
  eprice [(y).pos]

theorem pay_width : 0 ≤ mapWidth current :=
  mul_nonneg (y).pos.le (Nat.cast_nonneg _)

variable [Draw]

theorem group [Forecast.Ready] : (lattice current).Good (mapWidth current) :=
  let t := timing today
  let h : current.vintage.Fresh := Draw.today.fresh
  ⟨t.inherited_pos, t.inherited_price.mono (neg_nonpos.mpr pay_width),
    t.slow_price.mono ((neg_nonpos.mpr pay_width).trans (by eprice [(y).pos])),
    h.mz_pos,
    h.mz.mono (neg_le_neg (quarter.trans (by linarith only [pay_width]))), h.mz_int⟩

open AxK in
theorem wrap [ArcTheory] [ElemTheory] [AxK.Theory] [Cal.ZoomTheory]
    [T.Fill.Axis] : ∃ ψ, Wraps current ψ := by
  by_cases h : current.hall.lane = .main
  · exact wraps_main pay_width (ite_eq_left h)
  have f : current.vintage.Fresh := Draw.today.fresh
  refine wraps_disk pay_width h ?_ f.mz_int ?_ (f.mz.mono (neg_le_neg quarter))
  · intro x hx
    have d := T.Fill.Axis.disk h x hx
    rw [← cylrad_sq] at d
    constructor <;> nlinarith only [d.1, d.2, cylrad_nonneg x]
  intro k
  have a : 0 + 1 ≤ current.hall.mz :=
    IntK.add_one_le .zero f.mz_int f.mz_pos
  apply (k.abs_lt ExactPrice.one.low).not_ge
  rw [abs_one]
  rw [zero_add] at a
  exact a.trans (le_abs_self _)

section
variable [NomNext] [NextDraw] [FrontTheory] [Widget] [Ward] [Scallops]

theorem passage : Passage current ahead where
  now := ⟨FrontTheory.conditions.margin today, rfl, Draw.today.fresh, Draw.today.fresh.swash⟩
  next := ⟨FrontTheory.conditions.margin (run (i := 1) (by decide)),
    rfl, NextDraw.later.fresh, NextDraw.later.fresh.swash⟩
  hall := rfl
  step := sendsTo today

end

open Warden Relay

variable [Archive] [Now]

open Rotate in
theorem echo (hl : Scenario.lane = .main) (a b) :
    Gate.orbit current a b → Jetty.echo current a b := by
  rintro ⟨t, z, k, e⟩
  have h := today_bid .full
  rw [h.axial hl k.axial, Iso.pos_az_shift] at e
  exact ⟨_, e.symm, h.tick k.round⟩

variable [Forecast.Ready] [NomNext]
variable [Widget] [Press] [Loom] [Head] [T.Disk.Engine] [Pen.Press]
variable (p : Waters current ahead)

include p

theorem check : Gate.Check current where
  land := p.land
  healthy g := by
    have b : 0 < (g.door current).b := (y).year.B0_pos
    have m := Now.paid
    have cheap : -(1e3 * (g.door current).b) ≤ 0 := neg_nonpos.mpr (by positivity)
    exact
      { pos := b
        f := group.fast_pos.ne'
        mz := group.mz_pos.ne'
        symm z := m.symm z.1 z.2
        det z := (m.healthy z.1 z.2).det_neg.ne
        uniform := m.width.mono' (show _ ≤ 1e3 * ((y).x * c 100) from by eprice [(y).pos])
        price := fun z => (m.healthy z.1 z.2).price.mono cheap
        inv := fun z => (m.healthy z.1 z.2).inv_price.mono cheap
        per := fun _ _ _ _ j x => (today_bid .full).az j.round j.axial (Set.mem_univ x) }
  level := {
    lifts := LiftsOn.id.snd.post p.now.margin.lifts_level
    fixed := by
      rintro a b ⟨t, z, -, e⟩
      rw [e, az_pos, p.now.margin.level_time, p.now.margin.level_rot] }
  x_pos := p.now.margin.X_pos

theorem open_inner [Pass.CoverTheory] [Burden] [Entry] (q : Gate)
    (hj : q.j.val < 3) : (q.door current).Coverage :=
  q.inner hj (check p) p.now.swash.crest
    (current.vintage.eligible false)
    (fun _ ha v e _ => (((p.pay ha).rich v).pen e).aperture.light)
    (fun _ => Burden.bound (cut today) Entry.budget Now.paid.taut Now.paid.healthy)

theorem open_relay [Pass.CoverTheory] [Pass.CoverPlusTheory] [Cal.ZoomTheory]
    [ArcTheory] [AxK.Theory] [GenericTheory] [Canals.PathTheory] [Entry]
    [T.Bridge.Outlook] [T.Bridge.Survey] [Rider] [Cordial] [BadgeTheory]
    (hl : Scenario.lane = .main) (q : Gate) (hj : 3 ≤ q.j.val) :
    (q.door current).Coverage := by
  have hm : Scenario.mag.Valid dw := by
    have : dw = Scenario.magWt := by
      unfold Scenario.magWt; split
      · exact dw_late ‹_›
      · exact dw_early ‹_›
    rw [this]
    exact Scenario.mag_valid
  have hb := BadgeTheory.badge (Cordial.ok hl) (Draw.today.relay hl) p.now.foam _ hj
  let m := Now.paid
  refine q.relay (check p) hj hl (echo hl) (hm.pos T.hVal) ?_ hb
  refine Trek.affordable hm T.Bridge.Outlook.one_le (T.Bridge.Survey.view.span hl)
    (Entry.budget.venue.holAt) (fun v => (m.width.fix_fst v).holAt) m.taut.drift
    (Entry.budget.err_tiny.trans (by norm_num)) m.wholesome ?_
  change _ ≤ 1e5 * ((y).x * c 100)
  eprice [dw_mul hl today]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.Passport.still

/-! ## The short chords and angles -/

section

open Ultra ZoomCalc Stage Desk Calendar D.Geo Tracks T.Glide

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
attribute [local instance] Scenario.calendar

variable [Zoom] [Desk] [Compact] [Scenario]

omit [Bell] [T.Glide.Early] [AlmanacTables] in
theorem hall_s : Scenario.hall.s = Scenario.mag.s := by
  change K.of (arena Scenario.lane Scenario.world Scenario.point.env.ann).s =
    K.of ((@Block.scale _ _ _ Scenario.world) ^ T.sVal)
  apply congrArg (@K.of _)
  funext i
  let : UIdx := Scenario.world
  change photonWidth = d ^ T.sVal
  rw [T.sVal, Real.rpow_sub d_pos]
  rfl

variable [RSky.Lamp] [Cast] [Hand] [NomNow]

local notation "y" => slip 0

theorem narrow [FrontTheory] :
    current.hall.coneWidth current.slip.X (K.real 0.03) ≤ 0.001 := by
  have q := FrontTheory.conditions.margin today
  have hx : 10000 < (y).X :=
    Tracks.tiny (Price.ofNat 10000) q.X_exact.low q.X_pos (neg_neg_of_pos q.x_pos)
  rw [Act.map_ofScientific]
  change Scenario.hall.eta + (2 - 0.03) / (y).X ≤ _
  have : (2 - 0.03) / (y).X ≤ 0.0002 := by
    rw [div_le_iff₀ q.X_pos]
    linarith only [hx]
  linarith only [this, q.eta_tiny]

variable [Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head] [Pen.Press]
variable [Draw] [Ward] [Warrant]

theorem sight {a} (h : a ∈ inner (all current .full)) :
    Sighted current.vintage false a (beach current a) current.nom := by
  have f : current.vintage.Fresh := Draw.today.fresh
  obtain ⟨l⟩ := f.wiring
  have stamp := l.stamp false (inner_cell h)
  refine ⟨congrFun (stave_inner h), ?_, ?_, ?_, Draw.today.coat.healthy, ?_⟩
  · intro v
    change Pen.Glass.make _ _ _ (current.band .full a v) = _
    rw [band_inner h]; rfl
  · change (stave (current.stave .full a) 0).tiled = false
    rw [stave_inner h]
    exact stamp.sky.tiled 0
  · change 1000 * (y).annulusFee ≤ (y).x * c 99
    eprice [(y).pos]
  · intro v e x hp
    change Stave.Bright (((current.stave .full a v).wing e).chart.pad x) at hp
    rw [stave_inner h] at hp
    exact Draw.today.coat.quiet v (ballast_zone f
      (stamp.bound (stamp.holds e) (bright_pos hp)).1)

variable [Relay.Loom]

abbrev Litmus [NomNext] (plan : Year.Rank → Incidence.Plan)
    (a : Year.Cell) : Prop :=
  (beach current a).Focused current.nom ∧
    ∀ {v t}, Act.Query (troupe current ahead plan).toGeography a.rank v t →
      (beach current a).ClearAt v (Plate.shell ((troupe current ahead plan).energy v) t)

theorem clear_inner [FrontTheory] [AngleTheory] [T.Ridge] [Loop] [Cap] [T.Glide.Echo] [NomNext]
    (plan) {a} (ha : a ∈ all current .full) (s : sector current.hall.lane a = .inner) :
    Litmus plan a := by
  have h := mem_inner.mpr ⟨ha, sector_inner.mp s⟩
  obtain ⟨l⟩ := Draw.today.fresh.wiring
  refine ⟨AngleTheory.focused (sight h) l (inner_cell h), ?_⟩
  intro v t ht
  refine AngleTheory.clear (sight h) l (inner_cell h) v ht.unit ?_
  intro hx
  have p : Hall.length t.2 = 1 := by rw [Hall.length, ht.unit]; exact K.sqrt_one
  have e := T.Glide.Echo.holds.signal.scanner hall_s hx p ⟨ht.cone.1, ht.cone.2.trans narrow⟩
  have u := (ExactPrice.real (by norm_num : (1/1000 : ℝ) ≠ 0)).low
  rw [map_div₀, map_one, map_ofNat] at u
  exact u.of_abs_le ((abs_of_pos (by norm_num)).trans_le e)

end

/-! ## Waters and salvage -/

section

open ZoomCalc Stage Desk D.Geo Tracks Warden Relay T.Glide

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
attribute [local instance] Scenario.calendar

variable [RSky.Lamp] [Cast] [NomNow] [NomNext]
variable [Widget] [Press] [Loom] [Head] [T.Disk.Engine] [Pen.Press]

section

variable [Zoom] [Desk] [Compact] [Scenario] [Hand]

theorem salvage (p : Waters current ahead) (hl : Scenario.lane = .main)
    {j a v x} (hj : 2 ≤ j) (h : a ∈ levels) (s : Gulf.Salvage current j a v x) :
    Tracks.Across current false j a v x :=
  (p.now.afloat hl h).mpr (((p.map hl).plan.land p.now.foam).salvage hj h s)

variable [Archive] [Now] [Draw] [TrayBed] [Next] [NextDraw]
variable [FrontTheory] [Ward] [Scallops]
variable [Current] [Future] [Stave.Theory]
variable [Rider] [Cordial] [Grain] [Peaks] [Facia] [Lock] [Gulf.Channel] [Gulf.Pierhead]

theorem finance (f : Ferry current current .full) (g : Ferry current ahead .lite) :
    Waters current ahead := by
  have pier h := Gulf.Channel.pier (Cordial.ok h) (NextDraw.joint h) rfl
  have y := today_bid .full
  have z := lite_bid
  exact
    { passage with
      pay := equip Current.get.valid le_rfl
      pay' := equip Future.lite.valid z.x_mono
      map h :=
        ⟨Gulf.Channel.plan (Cordial.ok h) (y.relay h),
         fun j _ _ => ⟨y.relay_period h j, (y.frame h).lifts.through j⟩, (pier h).blur⟩
      map' h :=
        ⟨Gulf.Channel.plan (Cordial.ok h) (z.relay h),
         fun j _ _ => ⟨z.relay_period h j, (z.frame h).lifts.through j⟩, (pier h).blur_next⟩
      layout h := Gulf.Pierhead.layout (Cordial.ok h) (y.relay h) _ (.inl rfl)
      pier := pier
      ferry := f
      ferry' := g }

end

/-! ## The interface with disk geometry -/

section
variable [Zoom] [Desk] [Compact] [Scenario] [Hand]

omit [NomNext] [Press] [Head] [T.Disk.Engine] [Pen.Press] in
theorem sails {x x'} (k : T.Disk.Keeps current x x') (v s j) :
    Floats current s j v x x' := by
  intro r hr
  have h := k j.val r (marks_sub hr) v
  cases s
  · exact h.1
  · exact h.2

variable [Archive] [Now] [Draw] [TrayBed] [Next] [NextDraw]
variable [FrontTheory] [Ward] [Scallops]

variable [T.Disk.Bridgehead]

theorem season (hl : Scenario.lane ≠ .main) (p) :
    T.Disk.Season current ahead p := by
  have y := today_bid .full
  exact T.Disk.Bridgehead.season
    ⟨rfl, rfl, y.quay hl, lite_bid.quay hl, fun j => y.az j.round j.axial,
      passage.now.foam, passage.next.foam⟩ p

theorem open_disk (hl : Scenario.lane ≠ .main) (q : Gate) (hj : 3 ≤ q.j.val) :
    (q.door current).Coverage :=
  (season hl 0).coverage q.j hj _ _ _ _ _ _ q.start q.rise q.stop q.base q.limit q.gap
    q.scan q.sweep q.end_

variable [T.Disk.Atlas]

theorem ferry : Ferry current current .full := by
  intro a ha k v e _ _ m
  obtain ⟨hi, l⟩ := sector_disk.mp k
  have c := ((today_bid .full).quay l).guide.coast (mem_outer.mpr ⟨ha, hi⟩) v e
  exact sails ((season l 0).motion c current.slip.H_pos m) _

theorem ferry_next : Ferry current ahead .lite := by
  intro a ha k v e _ _ m
  obtain ⟨hi, l⟩ := sector_disk.mp k
  have c := (lite_bid.quay l).guide.coast (mem_outer.mpr ⟨ha, hi⟩) v e
  exact sails ((season l 0).motion c ahead.slip.H_pos m) _

variable [Current] [Future] [Stave.Theory]
variable [Rider] [Cordial] [Grain] [Peaks] [Facia] [Lock] [Gulf.Channel] [Gulf.Pierhead]

theorem waters : Waters current ahead :=
  finance ferry ferry_next

end

/-! ## Wind and angles -/

section
variable [Zoom] [Desk] [Compact] [Scenario] [Hand]

theorem wind_zero (j) : (troupe current ahead 0).Wind j where
  permit := Incidence.permit_zero current.slip.year.B0_pos _
  route _ h := False.elim h
  waste _ _ _ h := h
  scale _ _ _ := show (0 : K) ∈ _ from ⟨le_rfl, zero_le_one⟩
  period _ := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  still _ _ _ _ := rfl

variable [Archive] [Now] [Draw] [TrayBed] [Next] [NextDraw]
variable [FrontTheory] [Ward] [Scallops]
variable [Warrant] [AngleTheory] [T.Ridge] [Loop] [Cap] [T.Glide.Echo] [T.Disk.Bridgehead]

theorem steering_disk (hl : Scenario.lane ≠ .main) :
    Steering current ahead 0 := by
  have s := season hl 0
  have l (a) (ha : a ∈ all current .full) : Litmus 0 a := by
    rcases inner_or_outer ha with hi|hi
    · exact clear_inner _ ha (sector_inner.mpr (mem_inner.mp hi).2)
    · exact ⟨(s.now hi).focused, (s.now hi).clear⟩
  exact
    { wind := wind_zero
      focused a ha := (l a ha).1
      clear a ha := (l a ha).2
      route _ _ _ _ h := False.elim h
      disk _ ha k :=
        have g := s.now (mem_outer.mpr ⟨ha, (sector_disk.mp k).1⟩)
        ⟨g.clean, g.display⟩
      diskNext _ ha k := s.next (mem_outer.mpr ⟨ha, (sector_disk.mp k).1⟩) }

end

section
variable [Zoom] [Desk] [Compact] [Scenario] [Hand]
variable [Draw] [FrontTheory] [Ward]
variable [Warrant] [AngleTheory] [T.Ridge] [Loop] [Cap] [T.Glide.Echo]

theorem steering_main [Flare.Report] (hl : Scenario.lane = .main)
    (p : Waters current ahead) :
    ∃ plan, Steering current ahead plan := by
  have h : Flare.Settles current :=
    fun _ _ t => arrived (salvage p hl (by decide) top_level t)
  obtain ⟨plan, g⟩ := Flare.Report.get hl h
  have l (a) (ha : a ∈ all current .full) : Litmus plan a := by
    rcases inner_or_outer ha with hi|hi
    · exact clear_inner _ ha (sector_inner.mpr (mem_inner.mp hi).2)
    · have h := (mem_outer.mp hi).2
      exact ⟨g.focused ha h, g.clear ha h⟩
  exact ⟨plan,
    { wind := g.wind
      focused a ha := (l a ha).1
      clear a ha := (l a ha).2
      route j v z hz h := salvage p hl (by decide) ⟨by norm_num, by norm_num⟩
        (g.route j v z hz h).2.2
      disk _ _ k := ((sector_disk.mp k).2 hl).elim
      diskNext _ _ k := ((sector_disk.mp k).2 hl).elim }⟩

end

/-! ## Activation license -/

variable [Archive] [Now] [Draw] [TrayBed] [Next] [NextDraw]
variable [FrontTheory] [Ward] [Scallops]
variable [Current] [Future] [Stave.Theory]
variable [Rider] [Cordial] [Grain] [Peaks] [Facia] [Lock] [Gulf.Channel] [Gulf.Pierhead]
variable [Warrant] [AngleTheory] [T.Ridge] [Loop] [Cap] [T.Glide.Echo]
variable [Forecast.Ready] [Cal.ZoomTheory] [ArcTheory] [ElemTheory] [AxK.Theory] [GenericTheory]
variable [Entry] [Pass.CoverTheory] [Burden] [Pass.CoverPlusTheory] [Canals.PathTheory]
variable [T.Bridge.Outlook] [T.Bridge.Survey] [BadgeTheory]
variable [T.Disk.Atlas] [T.Disk.Bridgehead]
variable [T.Fill.Axis] [Flare.Report]

theorem activation [Zoom] [Desk] [Compact] [Scenario] [Hand] :
    Cape current ahead (refuge current) := by
  have h : ∃ plan, Steering current ahead plan := by
    by_cases l : Scenario.lane = .main
    · exact steering_main l waters
    · exact ⟨0, steering_disk l⟩
  obtain ⟨plan, s⟩ := h
  refine waters.cape s ?_ (Gate.campaign current ?_ ahead plan) group wrap
  · intro a ha k v e x hx
    obtain ⟨hi, l⟩ := sector_disk.mp k
    have c := ((today_bid .full).quay l).guide.coast (mem_outer.mpr ⟨ha, hi⟩) v e
    exact (mul_pos (by norm_num) current.slip.H_pos).trans_le (c.level hx)
  · intro q
    rcases lt_or_ge q.j.val 3 with hj|hj
    · exact open_inner waters q hj
    by_cases l : Scenario.lane = .main
    · exact open_relay waters l q hj
    · exact open_disk l q hj

attribute [local instance] still

public theorem cover : Cover where
  get := activation

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.Passport.cover

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
