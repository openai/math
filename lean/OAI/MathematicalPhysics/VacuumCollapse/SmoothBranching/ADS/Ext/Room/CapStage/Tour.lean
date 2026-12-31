module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage.Daybreak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage.Checkpoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankPersey
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.BasinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetTithe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportRegistry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Ward
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The next appointment

Renew the session terms, and return the earnings through the
enlarged treatment zone, in order to have the incoming price on a new
single year's docket. See AdS `rell`, `rattach`.

Also the final assembly for both the opening and the ensuing
tours; in particular the use of the banking credentials.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc Radial Crew Station

open Marshal Relay Ext.Stage Radial.Stage Silo Crown Zones AxK Ell Stage.Scenario
attribute [local instance] Scenario.calendar
open Calendar (slip)

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [Aperture] [Vista] [T.Glide.Early]
  [Backdrop] [DawnStock] [KRespond] [Script] [Cast]
  [AlmanacTables] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]
variable [NomNow]

section
variable [z : Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

abbrev today := singlePacket.now.lo

theorem today_const [Warden.Archive] [NowTheory] (hl : lane = .main) (v) :
    today.ledger v = today.ledger 0 := by
  by_cases ha : (slip 0).age = 0
  · have he := Calendar.today.early (by rw [ha]; decide)
    have hz := Scenario.zoom he
    subst z
    rw [today, first_brochure hl ha]
    rfl
  · simp [today, singlePacket, Office.lo, nowOffice, ha]

variable [NomNext]

abbrev tomorrow := doublePacket.next.lo

abbrev twosome : Coupon :=
  ⟨today, tomorrow, true, Calendar.dw⟩

abbrev single : Coupon :=
  ⟨tomorrow, tomorrow, false, Calendar.dw⟩

end

def tomorrow? : Stand → Bool
  | .ahead => true
  | .now => false

variable [NomNext]
variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset]

section
variable [z : Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Each member of a pair's docket, listed with angles frozen on this
lower side. -/
def Listings : Prop :=
  ∀ v s, ∀ a ∈ both.cells s, a.rank ≤ 8 ∧
    Listed (both.stave s a v) (twosome.day (tomorrow? s)) 0 a.rank

theorem listings [Warden.Archive] [NowTheory] (hl : lane = .main) : Listings := by
  intro v s a ha
  obtain ⟨cell, rank, -⟩ := Case.mem_cells.mp (selection_iff.mp ha).1
  simp [Case.hasRank] at rank
  refine ⟨rank.2, ?_⟩
  cases s with
  | now =>
    change Listed (today.stave _ _ _) today _ _
    have he : today.stave Case.slate.survey a v = today.stave Case.slate.survey a 0 := by
      unfold Brochure.stave
      rw [today_const hl v]
    rw [he]
    exact listed _ hl cell rank.1 _
  | ahead => exact listed tomorrow hl cell rank.1 0

end

variable [Grain] [Peaks] [Loom] [Facia] [Pen.Press] [Pen.Chief]

section
variable [z : Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

abbrev sharp := doublePacket.docket .white

abbrev X := today.treat 0

/-- Provisions for working with a pair through a return.
Sharper payment is only needed when the first member is at its
opening; then calls for motion through the lower chamber. -/
structure Tour : Prop where
  stamp : Certified now
  base : Certified both
  chamber : (slip 0).age = 0 → Certified sharp ∧ Fair sharp ⟨fun _ => calls today⟩
  bothWallet : Wallet.Sealed twosome
  nextWallet : Wallet.Sealed single
  wide {a} : a ∈ Wallet.bids → Avg.Wide both.top (X a)
  bond : Jetty.BandBond X
  pos : 0 < hall.d
  rows : Listings

namespace Tour
open scoped KArith
variable (t : Tour)
include t
section
omit [Pen.Press] [Pen.Chief]
theorem outer {x} (hx : x ∈ X 8) : both.alpha (0,x) = 1 := by
  have high := ((t.bothWallet.shore 0).treat (capped.mono hx (by norm_num))).1
  exact outer_ramp t.pos high

theorem wick {x} (hx : srad x ≤ 2.881) : x ∈ X 7.8 :=
  capped.mono ((t.bothWallet.shore 0).wick hx) (by norm_num)

theorem wide8 : Avg.Wide both.top (X 8) :=
  t.wide (by norm_num [Wallet.bids])

theorem posting : Posting both renewal twinMist (fun _ => ∅) :=
  ⟨t.base, ⟨renewal_armed, rfl, slots_renewal (.inl rfl)⟩, rfl, t.base.empty⟩

theorem posting_first (ha : (slip 0).age = 0) :
    Posting sharp renewal twinMist (fun _ => calls today) :=
  ⟨(t.chamber ha).1, ⟨renewal_armed, rfl, slots_renewal (.inr rfl)⟩, rfl,
   fun _ => ⟨_, (t.chamber ha).2, .rfl, .rfl⟩⟩

theorem located {s j x} (alive : Wallet.alive (twosome.day s) 0 j x) :
    srad x ∈ Set.Icc 2.99 3.01 := by
  cases s
  · exact ((t.bothWallet.patrol 0).located alive).2
  · exact ((t.nextWallet.patrol 0).located alive).2

theorem smaller : tomorrow.treat 0 9 ⊆ X (-9) := fun _ hx =>
  (t.bothWallet.patrol 0).promise_treat rfl (capped.mono hx (by norm_num))

end

variable [CouponTheory] [Stave.Theory]

theorem gone [AxK.Theory] : Desolate both := by
  intro v s a ha
  refine t.base.ready.expired ha (fringe_top _) ((t.rows v _ _ ha).2.dark ?_)
  intro x hx alive
  have near := t.located alive
  apply (fringe_exterior hx).not_gt
  rw [abs_lt]
  constructor <;> karith [near.1, near.2]

theorem clean : ∀ s, ∀ a ∈ both.cells s, ∀ x ∈ X 8, Washed (both.stave s a 0) x := by
  intro s a ha x hx
  obtain ⟨rank, listed⟩ := t.rows 0 _ _ ha
  exact t.base.ready.clean ha t.wide8
    (listed.smooth (((t.bothWallet.patrol 0).treat
      (show (8:ℝ) ∈ Wallet.bids by norm_num [Wallet.bids]) _ rank).clear _)) hx

theorem stable {U} (wide : Avg.Wide both.top U)
    (secure : ∀ d j, j ≤ 8 → Wallet.secure (twosome.day d) 0 j U)
    (v) : both.Stable v U := by
  intro s a ha
  obtain ⟨rank, listed⟩ := t.rows v _ _ ha
  exact t.base.ready.secure ha wide (listed.fenced (secure _ _ rank))

theorem passes [NewStock] (next : Certified aheadOnly) :
    Matched both aheadOnly (X (-9)) returnPay := by
  have bid : (-9:ℝ) ∈ Wallet.bids := by norm_num [Wallet.bids]
  have wide := t.wide bid
  have patrol := t.bothWallet.patrol 0
  refine forwards t.base next wide
    (t.stable wide (fun d j hj => (patrol.treat bid _ hj).secure d)) ?_
  intro v a ha
  obtain ⟨rank, listed⟩ := t.rows v _ _ ha
  exact t.base.ready.expired ha wide (listed.dark (patrol.treat_exp _ rank))

theorem turns [KeeperTheory] [NewStock] (next : Certified aheadOnly)
    (earn : Stationed (both.office 0) (X 7.8) 0.36
      (2 * renewal.first) renewal.goal (calls today) newMist) :
    Stationed (aheadOnly.office 0) (tomorrowPacket.now.lo.treat 0 9) 0.36
      (tankWidth (slip 1)) returnPay ∅ newMist := by
  rw [show tomorrowPacket.now.lo = tomorrow from ahead_brochure.symm]
  exact wrap earn rfl rfl rfl
    (fun _ hx => capped.mono (t.smaller hx) (by norm_num))
    (fun _ hx v => ⟨_, _, _, t.smaller hx, le_rfl, t.passes next v⟩)

variable [AxK.Theory]

/-- Match with the sharp docket over the polar chamber.
Both dockets by now cover two years! -/
theorem agrees (ha : (slip 0).age = 0) :
    Matched both sharp (floorCap (K.real Grain.p)) both.y.crewCut := by
  have harbor : Wallet.Harbor twosome 0 (floorCap (K.real Grain.p)) :=
    t.bothWallet.cap 0 (by norm_num) (by norm_num)
  have wide : Avg.Wide both.top (floorCap (K.real Grain.p)) := by
    intro x hx y hy
    have h : 0 ≤ renewal.y.B0 := by eprice [renewal.y.pos]
    have hy' : High 0 (y - x) := disc_anti h hy
    exact ⟨hx.1.high hy', hx.2.high seed_low (half_of_belt (by norm_num) hx.1) hy'⟩
  refine sharpen _ (j := 8) (.inr ⟨rfl, rfl, rfl⟩) t.base (t.chamber ha).1 wide
    (t.stable wide fun d j _ _ _ sways hx => harbor.secure d j sways hx (.inl ha)) ?_
  intro v s a ma rank
  exact t.base.ready.expired ma wide ((t.rows v _ _ ma).2.dark (harbor.expires _ _ rank))

variable [Warden.Archive] [NowTheory]
  [Beacon] [Pairs.Registry] [DawnProgram] [DawnPost] [Matinee]
  [Respond] [BoxOffice] [DawnLicense] [DawnShow]
  [MantelTheory] [Zones.SlideTheory]

theorem cue (hl : lane = .main) : Cue both X (calls today) := by
  by_cases ha : (slip 0).age = 0
  · have he := Calendar.today.early (by rw [ha]; decide)
    have hz := Scenario.zoom he
    subst z
    exact cue_first hl ha (t.posting_first ha) (t.agrees ha)
  · have h : today.slip.age ≠ 0 := ha
    rw [calls, ite_eq_right h]
    exact empty_cue t.posting

theorem launch [Crew.Theory] [KeeperTheory] [Marshal.Theory] [Banks.Theory]
    (hl : lane = .main) :
    ∃ prog, Offer both X (calls today) prog :=
  prepare_return t.posting rfl t.gone t.bond (fun _ => t.wick)
    t.wide8 t.clean (fun _ => t.outer) (t.cue hl)

end Tour

end

/-! ## Carrying the receipts -/

class OnTour : Prop where
  tour [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main → Tour

class ReturnSecured : Prop where
  exists_offer [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    ∃ prog, lane = .main → Offer both X (calls today) prog

class ReturnPost [Programmer] : Prop where
  offer [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → Offer both X (calls today) Programmer.program

section

variable [Warden.Archive] [NowTheory]
  [Beacon] [Pairs.Registry] [DawnProgram] [DawnPost] [Matinee]
  [Respond] [BoxOffice] [DawnLicense] [DawnShow]
  [MantelTheory] [Zones.SlideTheory]

theorem secured [AxK.Theory] [CouponTheory] [Stave.Theory]
    [Crew.Theory] [KeeperTheory] [Marshal.Theory] [Banks.Theory] [OnTour] :
    ReturnSecured := by
  constructor
  intro _ _ _ _ _
  by_cases hl : lane = .main
  · obtain ⟨prog, offer⟩ := (OnTour.tour hl).launch hl
    exact ⟨prog, fun _ => offer⟩
  · exact ⟨⟨⟨fun _ => ∅, fun _ => ∅⟩, id, .blank 0⟩, fun h => (hl h).elim⟩

end

section
omit [Peaks]

@[instance_reducible]
def programming [ReturnSecured] : Programmer :=
  ⟨ReturnSecured.exists_offer.choose⟩

theorem carry [ReturnSecured] :
    letI := programming
    ReturnPost :=
  letI := programming
  ⟨ReturnSecured.exists_offer.choose_spec⟩

end

section
variable [Programmer] [ReturnPost] [KeeperTheory] [Respond]

theorem license [OnTour] [Trunk] [DawnProgram] [BoxOffice] [CouponTheory] :
    Station.License := by
  constructor
  intro _ _ _ _ _ hl
  have t := OnTour.tour hl
  exact (ReturnPost.offer hl).booking (BoxOffice.ticket hl)
    (Trunk.showing hl) rfl (attaches t.base t.stamp)

omit [Peaks] in
theorem paying [NewStock] [Screening] : Noontime where
  showing hl := (ReturnPost.offer hl).earned hl
  close hl := (Screening.session hl).close.mono bill_closer

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.CapStage.secured
  SmoothBranching.ADS.Ext.Room.CapStage.programming
  SmoothBranching.ADS.Ext.Room.CapStage.carry
  SmoothBranching.ADS.Ext.Room.CapStage.license
  SmoothBranching.ADS.Ext.Room.CapStage.paying

end

section
open Ultra ZoomCalc Radial Crew Station
open Marshal Relay Ext.Stage Radial.Stage Silo Crown Zones AxK Ell Stage.Scenario
attribute [local instance] Scenario.calendar
open Calendar (slip)

variable [Request] [Design] [Forecast] [Block]
variable [Grain] [Peaks] [Loom] [Facia]

/-! ## Checkpoint analysis -/

section
variable [Zoom]

open Relay.Wallet

theorem breadth {b : Brochure} (f : FrameSafe b)
    {a} (ha : a ∈ bids) : Avg.Wide b.slip.year.B0 (b.treat 0 a) := by
  intro x hx y hy
  have cmp : b.slip.x * c 99 ≤ b.slip.year.B0 := by
    change b.slip.year.x * c 99 ≤ _
    eprice [b.slip.year.pos]
  have h : High (b.slip.x * c 99) (y - x) := disc_anti cmp hy
  have rok : rock b (awl b) (0, x) (0, y) :=
    .inl ⟨by simp, h.price⟩
  exact ((f.width.treat rok).cap
    ⟨le_trans (by norm_num) ha.1, ha.2.trans (by norm_num)⟩).mp hx

end

variable [Bell] [Aperture] [Vista] [T.Glide.Early] [AlmanacTables]
variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset]

section
variable [Zoom]

/-- Funds for checkpoint review, single year (either end).
Also used for the first year. -/
structure Voucher (p : Packet) : Prop where
  base : Certified (p.docket .slate)
  frame : Wallet.FrameSafe p.now.lo
  shore : Wallet.Shore p.now.lo 0
  still : Wallet.Still p.now.lo
  pos : 0 < p.hall.d

namespace Voucher
variable {p : Packet} (s : Voucher p)
include s

section
omit [Bell] [Aperture] [Vista] [T.Glide.Early] [AlmanacTables]

theorem wide {a} (ha : a ∈ Wallet.bids) :
    Avg.Wide (p.docket .slate).top (p.now.lo.treat 0 a) :=
  breadth s.frame ha

theorem shift {a} : ∀ x ∈ p.now.lo.treat 0 a, ∀ t,
    AxK.shiftT t x ∈ p.now.lo.treat 0 a := by
  intro x hx t
  change capped (Wallet.reliefX _ _ _) _
  rw [(s.frame.echo (s.still.tick _ _ _) x).treat]
  exact hx

end

omit [T.Glide.Early]
variable [Brief] {u : Hy Input} {t r : Hy Bus}

theorem impression_seal [Pen.Press] [Pen.Chief] [Display] [Crew.Theory]
    (pic : p.Picture u t r) {a} (ha : a ∈ Wallet.bids) :
    ((p.docket .slate).office 0).Seal 0 (Brief.reel u t r .slate).seat (p.now.lo.treat 0 a) := by
  refine (pic.link ⟨rfl, by decide⟩).seal s.base.ready s.base.bedside (.zero _) ?_
  intro x hx
  refine ⟨_, (s.wide ha x hx).trans (fun y hy => ?_)⟩
  exact outer_ramp s.pos (s.shore.treat (capped.mono hy ha.2)).1

theorem reads (pic : p.Picture u t r) {y} {x : Hy (V 4)} (h : Reads y x) :
    Reads (Wallet.reliefX p.now.lo 0 y)
      (Facia.treatRaw (imprint u) (Brief.loLedger u t r) x) := by
  refine ((s.frame.link pic.lo).treat trivial h).congr ?_
  refine .of_forall (fun [_] => ?_)
  rw [← pic.print]
  rfl

theorem halo_read (pic : p.Picture u t r) (y) (hy : y ∈ p.now.lo.treat 0 8)
    (x : Hy (V 4)) (h : Reads y x) :
    Ev (Facia.treatRaw (imprint u) (Brief.loLedger u t r) x ≤ 8.5) :=
  ((s.reads pic h).ev_lt (.real _) (capped.strict hy (by norm_num))).mono le_of_lt

theorem halo_write (pic : p.Picture u t r) (y) (x : Hy (V 4)) (h : Reads y x)
    (cost : Ev (Facia.treatRaw (imprint u) (Brief.loLedger u t r) x ≤ 8.5)) :
    y ∈ p.now.lo.treat 0 9 :=
  capped.mono (capped.of_le ((s.reads pic h).le (.real _) cost)) (by norm_num)

end Voucher

end

/-! ## Reading the return checkpoint -/

variable [Backdrop] [DawnStock] [KRespond] [Script] [Cast]
  [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]

/-- Funds at either end. The output stamp is on the next, single year. -/
class Arrived [NomNow] : Prop where
  stamp [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → Voucher singlePacket

class Returned [NomNext] [NewStock] : Prop where
  stamp [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → Voucher tomorrowPacket

variable [Brief] [Pen.Press] [Pen.Chief] [Display] [Respond]
  [KeeperTheory] [Crew.Theory] [AxK.Theory]

section
variable [NomNow] [Arrived] [Curtain] [stationArchive.Read]
  [DawnProgram] [BoxOffice] [Marshal.Theory]

theorem trunk_later [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (hl : lane = .main) (age : (slip 0).age ≠ 0) :
    Stationed (now.office 0) (today.treat 0 8) 0.35
      (tankWidth (slip 0)) arrival (calls today) twinMist := by
  rw [calls, ite_eq_right (show today.slip.age ≠ 0 from age)]
  have pic := Curtain.picture hl age
  have s := Arrived.stamp hl
  have adm := BoxOffice.ticket hl
  have b := reads_budget 0
  simp only [Mark.shift_zero] at b
  refine Impression.read
    (X := {x | Facia.treatRaw (imprint point) (Brief.loLedger point Cast.token Hand.old) x ≤ 8.5})
    ?_ (standing_of_pivot adm.twin tank_small rfl) adm.twin s.base.strong.toOK s.base.spin
    (s.impression_seal pic (by norm_num [Wallet.bids])) adm.twinReel.models
    (s.halo_read pic) s.shift b (.mon _) ?_
  · filter_upwards [Hand.checkpoint, Calendar.age_eq 0] with _ chk age'
    have hn : Desk.here.i ≠ 0 := by omega
    exact stationArchive.Read.get _ _ _ (chk hn) hl hn
  · change 100 * renewal.y.farPay ≤ 150 * renewal.y.farPay
    eprice [renewal.y.pos]

theorem fund_trunk [Warden.Archive] [NowTheory]
    [Beacon] [Pairs.Registry] [DawnPost] [Matinee]
    [PiecerAll] [Head] [Harmony] [CouponTheory] [Rotate.GlassTheory] [Stave.Theory] [Pavilion] :
    Trunk := by
  constructor
  intro z _ _ _ _ hl
  by_cases ha : (slip 0).age = 0
  · have he := Calendar.today.early (by rw [ha]; decide)
    have hz := Scenario.zoom he
    subst z
    have s := Arrived.stamp hl
    exact trunk_first hl ha s.base (s.wide (by norm_num [Wallet.bids]))
  · exact trunk_later hl ha

end

/-! ## Writing the return checkpoint -/

variable [NomNext] [NewStock] [Returned]

omit [Brief] [Display] [Respond] [Crew.Theory] [AxK.Theory] in
theorem fund_wrap [NomNow] [OnTour] [Noontime] [CouponTheory] [Stave.Theory] : Wrap := by
  constructor
  intro _ _ _ _ _ hl
  exact (OnTour.tour hl).turns (Returned.stamp hl).base (Noontime.showing hl)

omit [KeeperTheory] [T.Glide.Early] in
theorem send [Written] [Wrap] [Supper] [After] : stationArchive.Write := by
  constructor
  intro _ _ _ _ _
  unfold stationArchive
  refine ev_imp.mpr (fun hl => ev_imp.mpr fun _ => ?_)
  have hl : lane = .main := hl.exists.choose_spec
  have pic := Supper.picture hl
  have s := Returned.stamp hl
  refine Impression.write (Wrap.showing hl)
    (s.impression_seal pic (by norm_num [Wallet.bids])) (After.shows hl).twin
    (s.halo_write pic) (reads_budget 1) (.mon _) ?_
  unfold returnPay
  eprice [(slip 1).year.pos]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.CapStage.fund_trunk
  SmoothBranching.ADS.Ext.Room.CapStage.fund_wrap
  SmoothBranching.ADS.Ext.Room.CapStage.send

end

open Ultra ZoomCalc Stage Relay Silo Radial Crew Station
open Marshal Crown Zones AxK Ell

/-! ## From the banking credentials -/

section
variable [Zoom]

theorem still_generator {k : Case} (lo : ¬k.upper) (rnd : k.round)
    (τ) : Packet.Rotation k τ generators := by
  intro g hg
  rcases hg with one | ⟨mem,t,id⟩
  · exact .time one (fun h => (lo h).elim)
  rcases mem with one | rev | ⟨z,rot⟩
  · exact .time one (fun h => (lo h).elim)
  · intro v; exact .inr ⟨rnd, rev, congrFun id v, congrFun t v⟩
  · intro v
    exact .inl ⟨0, z, ⟨fun h => (lo h).elim, by simp [rnd]⟩, rot, by simp [id]⟩

end

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [Aperture] [Vista]
variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset]
variable [Grain] [Peaks] [Loom] [Facia] [Keel] [Rider]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Packet} {i : ℤ} {pr : Province} {τ : K → K → Prop}

section
variable {k : Case} (pay : p.Purse k i pr τ)
include pay

theorem certified (lo : ¬k.upper) (rnd : k.round) : Certified (p.docket k) :=
  let h := pay.license
  ⟨h.ready, h.bedside, h.kicker.rotary (still_generator lo rnd τ), h.alpha, h.wall⟩

theorem can_pay {w} (c : p.Climate k Calendar.dw Calendar.slow w) :
    Fair (p.docket k) w :=
  (pay.funds.use c).2

theorem stationary (lo : ¬k.upper) : Wallet.Still (p.brochure k .now) :=
  let h := pay.cash.nom_still lo .now
  ⟨h.toric, h.rev, h.const, pay.cash.blank lo _⟩

end

variable [Meridian]

theorem wallet {k} (pay : p.Purse k i pr τ) :
    Wallet.Sealed (p.ensemble k i).coupon :=
  Meridian.sealed pay.province pay.cash.ensemble

theorem voucher [Lock] (pay : p.Purse .slate i pr τ) : Voucher p where
  base := certified pay (by decide) rfl
  frame := Lock.frame pay.province pay.cash.ensemble.y
  shore := (wallet pay).shore 0
  still := stationary pay (by decide)
  pos := by
    rw [show p.hall = pr.hall from pay.cash.ensemble.y.hall]
    exact pay.province.conditions.coins.d.pos

end

variable [Meridian] [T.Glide.Early] [Backdrop]
variable [T.Ridge] [T.Glide.Loop] [MeridianBasin]

section

open Stage.Scenario
attribute [local instance] Scenario.calendar

variable [DawnStock] [KRespond] [Script] [Cast]
  [AlmanacTables] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]

omit [T.Ridge] [T.Glide.Loop] [MeridianBasin] in
theorem pay_arrived [NomNow] [StampBank] [Lock] : Arrived where
  stamp hl := voucher (StampBank.purse hl ⟨rfl, by decide⟩)

omit [T.Ridge] [T.Glide.Loop] [MeridianBasin] [T.Glide.Early] in
theorem pay_returned [NomNext] [NewStock] [TomorrowBank] [Lock] : Returned where
  stamp hl := voucher (TomorrowBank.purse hl ⟨rfl, by decide⟩)

theorem pay_tour [NomNow] [NomNext] [Arrived] [TripBank]
    [T.Bridge.Curtain] [Warden.Archive] [NowTheory] : OnTour := by
  constructor
  intro _ _ _ _ _ hl
  have x := Arrived.stamp hl
  have p := TripBank.purse hl (k := .slate) (.inl ⟨rfl, by decide⟩)
  refine ⟨x.base, certified p (by decide) rfl, ?_, wallet p,
    Meridian.sealed p.province p.cash.ensemble.z.solo, fun ha => x.wide ha,
    MeridianBasin.renew p.province p.cash.ensemble.y x.still, x.pos, listings hl⟩
  intro age
  have q := TripBank.purse hl (.inr ⟨rfl, age⟩)
  rw [calls, ite_eq_left (show today.slip.age = 0 from age)]
  exact ⟨certified q (by decide) rfl,
    can_pay q (.venue (j := .floor) (z := 0) trivial (by simp))⟩

end

variable [T.Glide.Early.Safe] [T.Bridge.Dawn] [T.Bridge.Outlook]

theorem pay_dawn [MorningBank] [LampTheory] [AirTheory] [D.Geo.Ward] [D.Geo.Scallops]
    [Beacon] [Beacon.Top] [Pen.Press] [Pen.Chief] [Pairs.Registry] [KeeperTheory] [Respond]
    [BackdropFit] [CouponTheory] [BandTheory] [Stave.Theory] [ArcTheory] [Room.Reservation]
    [Forecast.Ready] [Crew.Theory] [Marshal.Theory] [Banks.Theory] [AxK.Theory] [MantelTheory]
    [Zones.SlideTheory] [TransferTheory] : DawnSecured := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  let := AlmanacTables.dummy
  have p := MorningBank.purse (k := .dawn) rfl
  have q := MorningBank.purse (k := .crisp) rfl
  have quiet {k} (hk : k = Case.dawn ∨ k = Case.crisp) (i : ℕ) :
      morningPacket.Climate k Calendar.dw Calendar.slow (calm morningHush i) := by
    rw [calm, ← dawn_year]
    apply Packet.Climate.quiet hk
    change Wage.quiet dawn.slip.year 0 ≤ _
    rw [dawn_year]
    exact fee_mono (Nat.zero_le i)
  have birth : Wallet.Birth Province.dawn dawn :=
    ⟨Dawn.age _, fun _ => rfl, fun _ => rfl, MorningBank.agrees⟩
  refine launch (dw := Calendar.dw)
    ⟨certified p (by decide) rfl, wallet p, MorningBank.inner⟩
    (certified q (by decide) rfl)
    (LampTheory.lamp p.province (Dawn.age _))
    (fun i => can_pay p (quiet (.inl rfl) i)) ?_
    (Meridian.pier p.province p.cash.ensemble.y birth)
    (MeridianBasin.dawn p.province p.cash.ensemble.y (stationary p (by decide)) ?_)
  · intro i
    apply can_pay q
    rw [allDay, polar, upper, ← dawn_scale]
    exact .union (.union
      (.venue (j := .cap) (z := 0) trivial (by simp))
      (.venue (j := .opening) trivial (fun _ => bandOf_isTop dawn_d dawn_scale)))
      (quiet (.inr rfl) i)
  · have edge := Passport.fresh_dawn.swash
    exact ⟨edge.foam, edge.rich, fun _ hi e => edge.tide hi (D.Geo.Vintage.eligible _ _ _ e)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.CapStage.pay_dawn
  SmoothBranching.ADS.Ext.Room.CapStage.pay_arrived
  SmoothBranching.ADS.Ext.Room.CapStage.pay_tour
  SmoothBranching.ADS.Ext.Room.CapStage.pay_returned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage
