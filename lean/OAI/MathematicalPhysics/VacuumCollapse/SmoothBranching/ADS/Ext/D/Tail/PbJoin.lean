module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PbPB
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PbLaunch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PbExit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud.RiseBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Vault
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTreaty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Wake
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Wax yearly verification

The proofs for initialization and exit have a lot in common. We
run the extra tests to `Surveyed` for a year on a live bill
(before specializing away any spectator). Thus the somewhat
premium rates we need, the portfolios, the order placed with
the relay (the layer with gliding rays will be important), the
inner-shell wiring, clearance checks, guest geometry —
all can be checked on that live year. We then use the ledger
results of `Pb.Launch`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Wax.Era

open ZoomCalc Silo Silo.Passport Geo

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Inner shell -/

variable {e : Era} {a : Year.Cell}

private theorem fare : e.y.x * c 69 ≤ e.orbitToll.charge := by
  dsimp only [orbitToll]; eprice [e.y.pos]

private theorem yaw : e.orbitToll.η ∈ Set.Icc 0 e.orbitToll.η :=
  ⟨e.orbitToll_valid.fee_nonneg.trans e.orbitToll_valid.fee_max, le_rfl⟩

private theorem short (h : a.rank = 0) :
    (row a).diam e.y.dial = if isLip a then 20*e.a else e.DL := by
  simp [isLip, row, h]
  split <;> rfl

variable [Block] [Relay.Press] [T.Disk.Engine]

private theorem outer_high (ha : a ∈ outer e.retained) : a.rank = 4 := by
  obtain ⟨m, r⟩ := mem_outer.mp ha
  exact ((e.mem_retained.mp m).2).resolve_left (by intro h; rw [h] at r; contradiction)

section
variable [Widget] [Relay.Head] [Warrant]
variable (l : Wiring e.b.vintage)

private abbrev coil := l.skein false

private theorem post (ha : a ∈ Passport.inner e.retained) :
    Stamp l.toLayout false a ∧ Posted l.toLayout false a (e.stack.stave a) := by
  have m : a ∈ Passport.inner (all e.b .full) := inner_mono e.retained_sub ha
  have g := l.stamp false (inner_cell m)
  refine ⟨g, ?_⟩
  change Posted _ _ _ (Passport.stave (e.b.stave .full a))
  rw [stave_inner m]
  exact g.sky

omit [Block] [Relay.Press] [T.Disk.Engine] [Relay.Head] [Warrant] in
private theorem coil_diam (j) : (coil l a j).diam = (row a).diam e.b.vintage.dial :=
  e.y.pattern_diam _ _

variable (k : e.Lined)
include k l

private theorem rod (ha : a ∈ Passport.inner e.retained) (j) :
    e.Rod (coil l a j) (e.blade a j) := by
  obtain ⟨s, p⟩ := post l ha
  refine ⟨k.toCalibrated, s.spun j, fun z => p.holds z j, rfl, rfl, ?_, ?_⟩
  · rw [coil_diam]
    intro z x b
    obtain ⟨lo, hi⟩ := (s.bound (p.holds z j) (bright_pos b)).1
    exact abs_le.mpr ⟨le_trans (by linarith only [e.b.vintage.slip.diam_pos (row a)]) lo, hi⟩
  · intro _ _ leg
    rw [coil_diam]; exact (s.child leg).2

private theorem stringer (ha : a ∈ e.retained) (h : a.rank = 0) :
    e.Stringer a := by
  have m : a ∈ Passport.inner e.retained := mem_inner.mpr ⟨ha, by rw [h]; decide⟩
  refine ⟨(post l m).2.tiled 0, ?_, fun j => ⟨_, rod l k m j, (coil_diam l j).trans (short h)⟩⟩
  have n : Nameplate e.b.vintage e.stack e.retained := name_file e.retained_sub
  intro α β; rw [n.band a m]

private theorem inside [ArcTheory] [Pair]
    (n : Lining e.orbitToll.charge e.pose e.ann (zone e.b.vintage)) :
    Inner e.tests e.orbitToll e.stack e.retained e.ann (zone e.b.vintage)
      e.orbitToll.η (coil l) :=
  inner_file e.retained_sub n
    (.self l.fresh.seq e.orbitToll_valid fare yaw _)
    ⟨e.tests_valid, fun _ h => k.solid (test_extra h), fun _ h j => (rod l k h j).fair⟩

end
end Wax.Era
end

section
namespace Wax.Era

open ZoomCalc Silo Silo.Passport Geo Relay Stage Calendar

variable [Request] [Design] [Forecast] [Zoom] {e : Era}

/-! ## Applying to an actual live year -/

/-- Bill for sector calls. -/
abbrev bill (e : Era) : Stagebill :=
  ⟨if e.pb then 0 else 1, e.b, e.nomwidth⟩

private theorem inexpensive (k : e.Calibrated) : e.nomwidth ≤ e.y.x := by
  unfold nomwidth basefee
  have hx : e.y.x = e.y.old * e.y.oldPage.ratio := k.ycut.rate
  split
  · eprice [e.y.pos]
  · eprice [k.ycut.old_pos, hx]

variable [Block] [Ext.Aperture] [Vista] [Bell]
  [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar

/-- An era with its spectator, able to use the annual budgets. -/
structure Live (e : Era) : Prop where
  ready : e.Calibrated
  date : e.y = slip e.bill.i
  hall : e.hall = Scenario.hall
  vault : Vault e.bill

namespace Live
variable (h : e.Live)
include h

private theorem lining [ElemTheory] :
    Lining e.orbitToll.charge e.pose e.ann (zone e.b.vintage) :=
  (h.vault.coat.mono ((inexpensive h.ready).trans (show _ ≤ e.y.x * c 70 by
    eprice [e.y.pos]))).lining h.vault.fresh

private theorem lined [ElemTheory] : e.Lined :=
  ⟨h.ready, h.lining.healthy, fun z _ hx => h.lining.quiet z hx⟩

private theorem nominal {x} (hx : x ∈ e.J) (v y)
    (hy : |e.level y| ≤ 2 * |e.level x|) :
    e.nom v y = e.ann.gCart y := by
  apply h.vault.coat.quiet v
  obtain ⟨_, _, xp, xl⟩ := h.ready.J_court.view hx
  rw [abs_of_pos xp] at hy
  change |e.level y| ≤ 2*e.y.dial.Hdiam
  linarith only [xl, hy, h.ready.deep_quiet, e.DL_pos]

variable [Forecast.Ready]

private theorem roomy (main : Scenario.lane = .main) :
    Roomy e.orbitToll e.bill.i e.y e.nomwidth .full 4 := by
  have r : Calendar.Run e.bill.i := run (by dsimp only [bill]; split <;> decide)
  have u : e.y.Tailored := h.date.symm ▸ tailored main r
  have d : dw * s 650 < e.y.x := h.date.symm ▸ dw_mul main r
  constructor
  · change _ ≤ e.y.x * c 70
    eprice [d, inexpensive h.ready, u.finer_old, u.old_mul, u.old_pos]
  · intro _
    change 10^100 * (e.y.x * c 25) ≤ e.y.x * c 70
    eprice [e.y.pos]
  · intro bad; contradiction
  · exact ⟨_, .inr rfl, by rw [← h.date]; exact e.orbitToll_valid.charge_max,
      .inl (by rw [← h.date]; rfl)⟩

end Live

/-! ## Relay call

The only outer cells possible are gliders. We can pay the
normal rates with short option or without. The extra weather is
of the awake kind because of quiet nomination. -/

variable [Relay.Press] [T.Disk.Engine]

private abbrev lot (e : Era) : Lot :=
  ⟨.full, !e.pb, e.retained⟩

private abbrev order (e : Era) :=
  Order.single e.bill e.lot e.orbitToll

namespace Live
variable (h : e.Live) {a : Year.Cell}
include h

omit [Relay.Press] [T.Disk.Engine] in
private theorem lane_eq : e.hall.lane = Scenario.lane := by rw [h.hall]; rfl

private theorem sector_eq (main : Scenario.lane = .main) (ha : a ∈ outer e.retained) :
    sector e.hall.lane a = .relay :=
  sector_relay.mpr ⟨(mem_outer.mp ha).2, h.lane_eq.trans main⟩

private theorem stocked (main : Scenario.lane = .main) :
    e.lot.outer ⊆ Relay.Press.cells e.lot.survey.crop :=
  fun _ ha => (mem_cells_relay (h.sector_eq main ha)).mp
    (e.retained_sub (mem_outer.mp ha).1)

private theorem paid [Forecast.Ready] (main : Scenario.lane = .main) :
    e.order.OK Province.actual := by
  have k : e.lot.Paid e.bill e.orbitToll := by
    refine ⟨h.stocked main, fun _ ha => ?_⟩
    rw [outer_high ha]
    exact h.roomy main
  exact ⟨(h.vault.relay main).solo, fun d => by cases d <;> exact k,
    fun _ => rfl, (fun g => nomatch g), e.orbitToll_valid.charge_max, .inl rfl⟩

private theorem aware [ElemTheory] [ArcTheory] : e.order.Aware e.tests := by
  intro q hq
  have x := test_extra hq
  obtain ⟨a, rfl, r, w⟩ := h.lined.extra x
  refine ⟨a, ⟨r, ?_, ?_, ?_⟩, rfl⟩
  · intro d; cases d <;> exact h.lined.solid x
  · intro d; cases d <;> exact fun _ _ _ => w
  · intro d; cases d <;> exact fun _ hx ne => (ne (outer_high hx)).elim

variable [T.Glide.Early] [T.Disk.Atlas]

private theorem uses (ha : a ∈ outer e.retained) :
    Scenario.lane = .main := by
  by_contra hd
  have b : sector e.hall.lane a = .disk :=
    sector_disk.mpr ⟨(mem_outer.mp ha).2, h.lane_eq.symm ▸ hd⟩
  have := T.Disk.Atlas.rank ((mem_cells_disk b).mp (e.retained_sub (mem_outer.mp ha).1))
  rw [outer_high ha] at this; contradiction

variable [Widget] [Relay.Head] [ElemTheory] [ArcTheory] [Rider] [Cordial]

private theorem outside [Forecast.Ready] [Relay.Treaty] :
    Outer e.tests e.orbitToll e.stack e.retained e.ann (zone e.b.vintage) e.orbitToll.η := by
  by_cases main : Scenario.lane = .main
  · have c : e.ann = Province.actual.hall.ann := congrArg _ h.hall
    rw [c]
    exact (Relay.Treaty.give (Cordial.ok main) (h.paid main) h.aware).outer false
  · have no : outer e.retained = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun _ ha => main (h.uses ha))
    exact ⟨by rw [no]; exact Portfolio.valid_empty, fun ha => (main (h.uses ha)).elim⟩

variable [PiecerAll] [Harmony] [Fly.Armor.Echo]

omit [ElemTheory] [ArcTheory] in
private theorem glider (ha : a ∈ e.retained) (r : a.rank = 4) : e.Glider a := by
  have m : a ∈ outer e.retained := mem_outer.mpr ⟨ha, by rw [r]; decide⟩
  have main := h.uses m
  let t : Take := ⟨.fly, a.color, .full, !e.pb, e.b⟩
  have cell : a = t.cell := Year.Cell.ext r rfl
  have play : t.cell ∈ Relay.Press.cells t.crop := cell ▸ h.stocked main m
  have ok : t.Valid Province.actual :=
    ⟨t.in_cells.mp play, _, _, h.vault.relay main⟩
  have wake := Fly.Armor.Echo.wake (Cordial.ok main) (by rfl) ok
  have k : sector e.b.hall.lane t.cell = .relay := cell ▸ h.sector_eq main m
  rw [cell]
  have s : e.b.stave .full t.cell = t.stave := by
    funext v
    rw [Brochure.stave, Ticket.stave, k]; exact t.press_stave v
  have b : e.b.band .full t.cell = t.band := by
    funext v
    rw [Brochure.band, Ticket.band, k]; exact t.press_band v
  have g z : (e.stack.lobby z).glass t.cell = Fly.Armor.glass t z := by
    unfold Fly.Armor.glass
    rw [← s, ← b]
    rfl
  constructor
  · intro j
    change Fly.Echoes _ _ _ (fun z => (Passport.stave (e.b.stave .full t.cell) z).wing j)
    rw [s]; exact wake.echo j
  · intro z z' _ x hx ξ _ i
    beta_reduce
    rw [g, g]
    exact wake.still (h.nominal hx) ξ z z' i

end Live
end Wax.Era
end

section
namespace Wax.Era
open ZoomCalc Silo Silo.Passport Geo Crown G G.Head

variable [Request] [Design] [Forecast] [Zoom] {e : Era}

/-! ## The guest -/

private theorem gambit (k : e.Calibrated) :
    (e.cloud e.trial).Gambit e.youngIssue e.basefee where
  same := rfl
  valid := k.trial_court.valid
  margin := k.trial_court.margin _ k.overhead.2.2.1
  stride p d hp le := by
    dsimp only [cloud]
    constructor <;> linarith only [le, (k.trial_court.center hp).depth_pos, e.tz_min d, e.rx_min d]

variable [Pen.Press] [Camera] [Flute] [Heads]
variable [CameraLaw] [D.E.Size] [Maker] [Office] [Company]

private theorem small (k : e.Calibrated) (hi : e.youngIssue.Credible) (j) :
    Migration.Small e.pocketCore (fun _ : Unit => fun z => (e.visitor j z).chart) := by
  obtain ⟨a, ha⟩ := CameraLaw.album (LongBand.photo e.youngIssue) (hi.ready.picture 0)
  unfold visitor
  rw [Company.geo, Issue.chord, roll_east hi a]
  intro _ _ _ hp
  refine (k.nearby (LongBand.pad ha j hp)).trans ?_
  linarith only [k.W_a, e.a_pos]

/-! ## Putting together -/

open Ext.Stage Crown.Stage Relay

variable [Block] [Ext.Aperture] [Vista] [Bell] [AlmanacTables] [Script]
  [Jump] [Echo] [ArcTheory] [T.Glide.Early] [Desk] [Desk.Compact] [Scenario]
  [Relay.Press] [T.Disk.Engine] [Widget] [Relay.Head] [Rider] [PiecerAll]
  [ElemTheory] [Pair] [Ward] [Warrant] [Cordial] [Harmony]
  [T.Disk.Atlas] [Forecast.Ready] [Relay.Treaty] [Fly.Armor.Echo]

private theorem Live.surveyed (h : e.Live) (hi : e.youngIssue.Credible) :
    e.Surveyed := by
  obtain ⟨l⟩ := h.vault.fresh.wiring
  have i := inside l h.lined h.lining
  have o := h.outside
  have c : ClearG e.b.filmIssue e.tests e.orbitToll e.orbitToll.η :=
    (gambit h.ready).clear e.orbitToll_valid le_rfl
  refine ⟨h.lined, i.merge o,
    c.welcome hi e.tests_valid e.orbitToll_valid fare yaw i o h.lined.healthy,
    fun ha => stringer l h.lined ha, fun ha => h.glider ha,
    small h.ready hi, fun hw => (gambit h.ready).wax hw, ?_⟩
  exact fun j made _ hm => (gambit h.ready).wish hi e.orbitToll_valid j made hm
    (fun _ hx _ s => h.ready.guest_leg hx ((le_abs_self _).trans s.child) s.shallow)

end Wax.Era
end

section
open ZoomCalc Silo Silo.Passport Stage Stage.Scenario Wax Wax.Era Geo G G.Head

attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block] [Ext.Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast] [Plate.Rules] [RSky.Lamp]
variable [Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [E.Size] [Maker]
variable [T.Glide.Early] [NomNow] [Relay.Head]
variable [J.Anchor.Oracle] [J.Trainer.Lease] [Office]

variable [ArcTheory] [ElemTheory] [Press] [DSL.ChartTheory] [HullTheory]
variable [Camera] [Flute] [Heads] [Relay.Rider] [Relay.PiecerAll]
variable [CameraLaw] [Company] [Jump] [Echo] [Echo.SlideTheory] [Pair] [Ward] [Warrant]
variable [Forecast.Ready] [Relay.Cordial] [Relay.Harmony] [T.Disk.Atlas]
variable [Relay.Treaty] [Relay.Fly.Armor.Echo] [Tabs.Theory] [Pen.Glass.Theory]

/-! ## Initialization -/

theorem pbPB [WaxBasePB] [Draw] [Gallery] : PbPB where
  pb hy g p f h := by
    intro e
    have a : e.Anchor := (WaxBasePB.base hy h).anchor
    have b : e.bill = todayBill := by rw [todayBill, wage, ite_eq_left hy]; rfl
    have k : e.Live := ⟨a.toCalibrated, rfl, rfl, b.symm ▸ Draw.today⟩
    have l := (k.surveyed Gallery.get.credible).launch
    exact ⟨_, l.pb a rfl, l.firm⟩

/-! ## Year-end -/

variable [NomNext] [LastBed] [LastPlate]

theorem pbExit [WaxBaseExit] [NextDraw] [NextGallery]
    [Clip.Valid] [Warden.RepairTheory] [Echo.FlowTheory] : PbExit where
  exit w p h := by
    intro e
    have k : e.Calibrated := (WaxBaseExit.base w p h).anchor.toCalibrated
    -- First run geometry with all spectators, then specialize.
    let t := {e with ledger := ahead.ledger}
    have send : (Calendar.slip 0).SendsTo (Calendar.slip 1) := Calendar.sendsTo Calendar.today
    have b : t.bill = laterBill := by
      have eq : t.nomwidth = advance := congrArg (· * (c 98 : ℝ)) send.old
      rw [bill, eq]; rfl
    have tc : t.Calibrated :=
      ⟨k.ycut, k.zcut, k.step, k.ytime, k.ztime, k.pb, k.u_pos, k.init, k.exit,
        k.regular, k.lam, k.mz_pos, k.integer⟩
    have tl : t.Live := ⟨tc, rfl, rfl, b.symm ▸ NextDraw.later⟩
    have start : e.Launch := (tl.surveyed NextGallery.get.credible).launch.pause
    -- The cabinet in the excursion lets us play the old moves.
    have prior := (Clip.Valid.ready true).toStock
    obtain ⟨l, v⟩ := h.voucher
    have inherits : e.Transit w l := by
      refine ⟨rfl, prior.entry, prior.det, prior.vol, ⟨e.a, e.a_pos.le, ?_⟩,
        fun _ => rfl, ?_, ?_⟩
      · have matchParams : e.juncture = J.Ride.param Clip.purse := by
          unfold juncture J.Ride.param Year.junction
          congr 1
          exact send.x
        rw [departed, matchParams]; exact v
      · intro z
        have cast : (fun y => (e.g (z 2) y).map KC.ofK) = w.g 0 :=
          (funext h.cast).symm
        funext x
        rw [Cloud.pose_pull, cast]; rfl
      · intro a ma nl j m leg
        obtain ⟨mem, r⟩ := e.mem_retained.mp ma
        have seen : a ∈ (Clip.cabinet true).cells :=
          Clip.mem_cabinet.mpr ⟨mem, r.imp (fun i => ⟨i, nl⟩) (fun i => ⟨rfl, i⟩)⟩
        exact ⟨_, ⟨a, seen, j, m, leg, rfl⟩, rfl⟩
    exact ⟨_, inherits.active k start, start.carrier k l,
      l, inherits.owns k, fun _ hd _ => inherits.save k hd⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.pbPB SmoothBranching.ADS.Ext.D.Tail.pbExit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
