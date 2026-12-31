module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Broker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerMigration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.RatesCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Wallet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Aura
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Canopy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Peter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceSplice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceSpliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Cape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportItinerary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBowlOpening
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Serve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.FoyerFacing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerReceipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceGuarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Released
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Polish
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.OrthPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stave.Factory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloBinderWalls
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHallRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Accuracy and activation

This continues `Opening` with the results paying for the correction
passes, identifying the actual activated products, and closing the
books.

Flow:

* For earnings at the entrance to a year: `Receipt` (check either
  initial earnings or the carried ones).
* `Walnut`: overlap earnings. Tomorrow's wages come from renewal;
  compare globally at lower precision to keep today's wages as well.
* `Armada`: prepare data for activation; in particular hire the guest
  for the actual terrain and mixed configuration.
* `Acorn`: apply activation to get a configuration with the earnings.
  Keep the resulting bed and plate (`makeBed`, `makePlate`).
* `Serve`: extract the guarantees at this milestone (the next portfolio
  is uncovered by peeling).
* `Wash`, `income.Write`: outgoing earnings can be carried to a
  subsequent year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Overlap prices

When renewing we want two sets of prices: on most of the arena
today's, and on a region protected through the passes, tomorrow's.

Tomorrow's prices are much higher. These come directly from the renewal
mechanisms for near and far regions (`MixWaiver`). To keep today's price
as well, compare against the year entrance. Here a **global** invoice
comparison pays for the additional waves in the renewed configuration.
Indeed they're at *tomorrow's* scale—even to see the cheapest added
waves we'd have to compare to prices much higher than today's.

See ADS, especially the descriptions of the charges
and the logic on later overlaps.
-/

section
open Ultra ZoomCalc Stage Stage.Scenario

/-! ### Entrance earnings -/

section
variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables]
variable [Script] [RSky.Lamp] [Cast] [TrayCoat] [TrayBed] [TrayPlate] [NomNow]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Loom] [Relay.Head]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker] [Plate.Gallery]
variable [Warden.Archive] [RenderTheory] [Passport.Current] [Forecast.Ready] [FrontTheory]
variable [D.Tail.PBFeeds] [Plate.Portal] [Plate.Theory] [Glaze] [Cup] [income.Read]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

/-- Test, reading the year agreement from the checkpoint brought by
the previous step. -/
theorem reentry [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (old : (y).age ≠ 0) :
    EntryHere := by
  intro v
  have b := RenderTheory.copy old v
  have m := FrontTheory.conditions.margin Calendar.today
  refine enter old b.through (Cup.link old v) ?_
    (fun _ => m.scan_radius (by constructor <;> norm_num)) (fun t hr => ?_)
  · obtain ⟨_, _, _, a⟩ := Plate.Portal.tagged old
    rw [Plate.Portal.static old v]
    exact a.target
  · have r := Cup.period_time v t hr
    refine ⟨⟨r.1, r.2, fun z hz => ?_⟩, fun j x => ?_⟩
    · simpa only [add_zero] using Plate.Portal.ready.toCurrency.target_periods.round
        _ _ hr v (Plate.band_subset_slit hz)
    · simpa only [Rotate.Iso.pos_az_shift, shiftT] using Passport.Current.get.through j v v t 0
        (by simpa using hr) (by simp) x

open D.Tail
variable [Tender] [Peter]

private theorem entrant [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : EntryHere := by
  by_cases old : (y).age ≠ 0
  · exact reentry old
  · exact Peter.entry (not_ne_iff.mp old)

theorem makeReceipt [Foyer.Seal] [InTab]
    [Cal.ZoomTheory] [Warden.LowTheory] [Foyer.FrameTheory] [Plate.ShellTheory] :
    Receipt where
  entry := entrant
  bare_density v x scan :=
    (bare entrant v x (Passport.Current.get.bottom (by decide) v x) scan).1
  bare_graph v x scan :=
    (bare entrant v x (Passport.Current.get.bottom (by decide) v x) scan).2

end

/-! ### Common back point -/

section
open Plate
variable [Zoom] [Theory] {w w' : ℝ} {p q : Plate K}

/-- If only the reference energy changes, the target difference is
easy to price: read at the common back point. -/
theorem paid_target (hp : Valid w p) (hq : Valid w' q) (s : q.S = p.S)
    {e : ℝ} (h : Paid e (q.H - p.H)) :
    Paid e (q.target - p.target) := by
  intro r hr
  rw [Pi.sub_apply, hp.read.local_eq hq (band_subset_slit hr) (by simp [s])]
  exact h _ (hp.read.back_map.band_mem hr)

end

/-! ### Comparison fee -/

variable [Request] [Design] [Forecast]

/-- Fee at which we can afford changes during renewal. -/
def fee (a : Year) : ℝ := a.P 31

section
open scoped XPay
variable (a : Year)

theorem cash (j : Year.Rank) : 54.49 * a.p j ≤ fee a :=
  calc
    _ ≤ a.P j := by
      rw [Rates.P_eq, mul_comm]
      exact mul_le_mul_of_nonneg_left (by norm_num) (Rates.p_pos ..).le
    _ ≤ _ := Rates.P_max a j

theorem fee_pos : 0 < fee a :=
  Rates.P_pos ..

theorem fee_sky : fee a ≤ a.f * a.menu.v 234.73 := by
  change a.f * a.menu.v 234.5 * (10^32)^31 * 10^15 ≤ _
  xpay a.pos []

theorem invoice_charges (b : Year) (next : a.menu.Next b.menu) (h : b.x = a.f) :
    fee a + 10000 * (b.x * c 191) ≤ 3 * fee a ∧
    fee a ≤ 0.99 * b.cheap 0 ∧
    fee a ≤ b.cap := by
  rw [show fee a = a.f * a.menu.v 234.5 * (10^32)^31 * 10^15 from rfl,
    Rates.cheap_eq, Rates.p_zero]
  xpay a.pos [next, h]

end

variable [Block] [Bell] [AlmanacTables]
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1
local notation "fee₀" => fee (Slip.year y)

/-! ### Margins -/

variable [Aperture] [Vista] [Script]
attribute [local instance] Scenario.calendar

local notation "u" => hall.coneWidth (Almanac.X (Slip.toAlmanac y))

section
open Hall.TestRender
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

theorem cone_anti : Antitone u :=
  (coneWidth_strictAnti hall (mon_pos _)).antitone

theorem scan_pull {a b : K} (h : a ≤ b) {x} (s : hall.Scan (y).X b x) :
    hall.Scan (y).X a x :=
  ⟨((front_strictMono (mon_pos _)).monotone h).trans s.1,
   fun hl => (s.2 hl).trans ((rim_strictAnti (mon_pos _)).antitone h)⟩

end

variable [T.Glide.Early] [RSky.Lamp] [D.Geo.Widget]
variable [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [Cast] [NomNow] [NomNext] [TrayCoat] [MixBed]

/-! ### Keeping today's price -/

section

variable [TrayBed] [Warden.Mix] [Foyer.Seal] [InTab] [MixTab]
variable [Warden.LowTheory] [Plate.ShellTheory] [Foyer.FrameTheory]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Comparing from the entrance to the overlap. Assume an agreement
of effective Hamiltonians to the global fee. -/
theorem keep_graph
    (v : K)
    (delta : ∀ r ∈ Plate.fullBand,
      Price fee₀ (mixBundle.H v r - inBundle.H v r)) :
    Plate.Paid fee₀ ((mixPrize v).graph - (inPrize v).graph) := by
  intro r hr
  have hi := InTab.offer.film.frame v
  have hg : High 0 (MixBed.g v r.1 - TrayBed.g v r.1) :=
    (Warden.Mix.price v r.1).high (mul_pos (by norm_num) (fee_pos _))
  refine hi.compare (MixTab.offer.film.frame v) hr hg ?_
  simpa only [KC.sub_re, hi.zero hr, sub_zero] using (delta _ (hi.band_read hr)).re

open Invoice
variable [RawTheory] [Guarantee]

/-- Today's global density and graph fee. To the incoming charges
add precisely next year's pens with blank ink. -/
theorem renewed [D.G.Office] [Foyer.ReceiptTheory] (v : K) :
    (∀ x, Price fee₀ ((mixPrize v).E x - (inPrize v).E x)) ∧
    Plate.Paid fee₀ ((mixPrize v).graph - (inPrize v).graph) := by
  have hv := InTab.offer.visible v
  have h := InTab.offer.invoice v
  have h' := MixTab.offer.invoice v
  have join : mixBundle.invoice v =
      Ledger.year (z).year (mixBundle.stage (current.ledger v) (ahead.ledger v) .ahead)
        mixBundle.fast 0 ++ inBundle.invoice v := by
    unfold Bundle.invoice Call.invoice
    rw [Ledger.year_empty, List.append_assoc]
    rfl
  rw [join] at h'
  obtain ⟨bed, cheap, cap⟩ := invoice_charges (y).year (z).year (Desk.menu_next 0) (by
    change Desk.fw 0 = Desk.xw 0 * (Desk.menu 0).ratio
    rw [Desk.fw_eq, Desk.stride, Desk.Compact.compact])
  have i := h.changeE cap
  have j := h'.changeE cap
  refine (j.agree i (Score.World.wide_univ _) (Score.World.views_univ _) ?_ ?_).elim
    fun de dh => ⟨fun x => de x trivial, keep_graph v dh⟩
  · refine (Align.delete ?_).append (.univ i.valid (.inl (hv.changeE _)))
    intro e he
    obtain ⟨a, -, rfl⟩ := (Ledger.mem_year ..).mp he
    have g := Panel.Valid.toGood (j.valid _ (List.mem_append_left _ he))
    exact .expensive (g.expensive99.mono (cheap.trans (mul_le_mul_of_nonneg_left
      (Rates.cheap_min ..) (by norm_num))))
  · exact fun x _ => Raw.Plain.price_sub_iff.mpr ((Warden.Mix.price v x).mono bed)

end

section
variable [Relay.Loom] [TrayBed] [TrayPlate] [Receipt] [MixPlate]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
open Hall.TestRender

/-- Transfer entry earnings to the overlap. -/
theorem keep_today
    (v : K)
    (density : ∀ x, Price fee₀ ((mixPrize v).E x - (inPrize v).E x))
    (graph : Plate.Paid fee₀ ((mixPrize v).graph - (inPrize v).graph))
    (target : Plate.Paid fee₀ ((MixPlate.p v).target - (TrayPlate.p v).target))
    (j : Year.Rank) (x) (scan : hall.Scan (y).X 0.02 x)
    (reach : current.through ((j.val : ℤ) - 1) v x ≤ 0.96) :
    (mixPrize v).Fits hall (u 0.02) (54.1 * (y).year.p j) (MixPlate.p v) x := by
  have m : (0.005 : K) ≤ 0.02 := by norm_num
  have h := Receipt.entry v j x (scan_pull m scan) (reach.trans (by norm_num))
  have h' := h.change_plate (p' := MixPlate.p v)
    (fun _ un _ => (target _ (exactPrice_unit un)).mono (cash _ j))
  refine (h'.change_prize ?_ ?_).mono (cone_anti m) ?_
  · exact (density x).mono (cash _ j)
  · exact fun _ un _ => (graph _ (exactPrice_unit un)).mono (cash _ j)
  · exact mul_le_mul_of_nonneg_right (by norm_num) (Rates.p_pos ..).le

end

open D.Tail

variable [Relay.Loom] [TrayBed] [TrayPlate] [Receipt] [MixPlate]
variable [Warden.Mix] [Foyer.Seal] [InTab] [MixTab]
variable [Warden.LowTheory] [Plate.ShellTheory] [Foyer.FrameTheory]
variable [RawTheory] [Invoice.Guarantee] [D.G.Office] [Foyer.ReceiptTheory]
variable [Plate.Gallery] [PBFeeds] [Plate.Portal] [Plate.Theory]
variable [CapeHands] [Cape] [Room.Far] [Room.Splice] [Plate.Loom]
variable [J.Anchor.Oracle] [J.Trainer.Lease] [Aura]

theorem makeWalnut [Room.Spliced] : Walnut where
  today v := by
    refine keep_today v (renewed v).1 (renewed v).2 (paid_target
      (Plate.Portal.ready.works.valid v) (Plate.Loom.clad.works.valid v) ?_ ?_)
    · rw [Plate.Loom.mix]
      rfl
    · intro r hr
      rw [Plate.Loom.mix]
      simp only [Plate.blend, Pi.sub_apply, Pi.add_apply, add_assoc, add_sub_cancel_left]
      exact ((Cape.paid _ _ hr).add (Room.Splice.paid _ _ hr)).mono
        (le_mul_of_one_le_left (fee_pos _).le (by norm_num))
  tomorrow v k x scan now future := by
    by_cases far : Far hall x
    · exact Room.Spliced.far v k x scan now future far
    · exact Aura.near v k x scan now future far

end

/-!
## Activation data: the scenery

Prepare the scenery qualification packet for the correction planner.
This includes terrain for both the current year and an advance on the
year ahead; a coordinate map; and data to allow the guest at the
meeting of the two years.

For the milestone perspective including ADS locators, and how we
check hiring conditions.
Here we first do much of the work for general printer data (`Depot`);
then specialize to actual year data (`fleet`). The result is `Armada`:
we have a licensed `Camp`, suitable for activation with the
required reservations.
-/

section

open ZoomCalc D.G Passport Credit

theorem bound_off_patch [Zoom] {f : K → K4 → K} {t v x} (h : x ∉ Act.patch f t v) :
    f v x ≤ K.real t :=
  not_lt.mp fun e => h fun _ hs => (K.real_strictMono hs).le.trans e.le

variable [Request] [Design] [Forecast] [Zoom]
variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]

/-- Base data for the planner coming from portfolio printer data for
two years. -/
structure Depot where
  y : Brochure
  z : Brochure
  map : K4 → K4

namespace Depot

def point (v : Unit → K) : Sky := calm (v ())

def printScene (b : Brochure) (q : Survey) : Crown.Scene Unit Unit where
  leaflet := b.slip.leaflet
  lobby p := b.lobby q (p.2 ())
  aux a := {(folio b q).scene.aux a with mast := fun p => masts b q false a (p.2 ())}

variable [D.E.Size] [Office] (d : Depot)

/-- Guest issue from the first portfolio. -/
abbrev i := d.y.filmIssue

/-- Correction planner parcel on these two portfolios. -/
def parcel : Parcel where
  y := d.y.slip.year
  z := d.z.slip.year
  Λ := d.y.hall.lam
  group := lattice d.y
  map := d.map
  now := all d.y .full
  ahead := all d.z .lite
  scene
    | .now => printScene d.y .full
    | .ahead => printScene d.z .lite
  guest := cameo d.i.menu
  ruling j _ := Office.geo d.i j
  area _ := d.i.area
  cold _ := d.i.cold
  move _ := Office.move d.i

def visitor : Visitor d.parcel where
  single _ := Office.single d.i 0 0
  pilot _ := Office.pilot d.i

/-! ### Reindexing terrain

The terrain for the planner (with one spectator) is pulled from
each portfolio (with a full Sky of spectator parameters) by specializing
to observers with no time or longitude translation.

We only need describe this for the maximal board.
-/

def folder : Crown.Stand → Portfolio (Fin 3)
  | .now => folio d.y .full
  | .ahead => folio d.z .lite

def world :=
  terrain d.parcel.full.plan d.folder (fun j _ => Office.geo d.i j)

omit [D.E.Size] [Office] in
theorem sky_eq (b : Brochure) (q : Survey) :
    printScene b q = (folio b q).scene.reindex (fun p => ((), point p.2)) := by
  unfold printScene Crown.Scene.reindex
  congr 1
  · funext p
    exact (lobby_calm b q false _).symm
  · funext a
    dsimp only
    congr 1
    funext p
    exact (mast_calm _ _).symm

abbrev slide := Crown.casePull (fun _ : ℕ => ()) (fun _ => point)

theorem terrain_eq : d.parcel.full.terrain = d.world.reindex slide := by
  unfold Board.terrain Crown.Terrain.reindex
  congr 1
  funext s
  unfold Parcel.scenes parcel
  cases s <;> dsimp <;> rw [sky_eq] <;> rfl

section
open Tabs
variable [ArcTheory]

omit [Request] [Design] [Forecast] [Block] [D.Geo.Widget] [Relay.Press]
  [T.Disk.Engine] [Relay.Head] [D.E.Size] [Office] in
theorem point_mild : Stave.Mild point :=
  .pi (by intro i; fin_cases i; exact .const _; exact .const _; exact .apply .id ())

omit [ArcTheory] in
theorem charge_nonneg : 0 ≤ d.parcel.toll.charge :=
  mul_nonneg d.parcel.y.pos.le (Nat.cast_nonneg _)

theorem slide_reindexes :
    Stave.Reindexes (Function.curry slide) (Air (broad d.parcel.toll)) d.parcel.air :=
  fun _ h =>
    let hp := Cue.uniform h Set.Subset.rfl
    ⟨fun _ _ => rfl, fun _ => point_mild.prodLeft.pre (mul_nonneg (by norm_num) d.charge_nonneg) hp⟩

/-- The earlier (faster) portfolio has requisite portraits against
the issue. -/
abbrev timely :=
  Earlier (broad d.parcel.toll) d.parcel.toll d.i (d.folder .ahead) d.parcel.ahead

theorem portrait (h : d.timely) {b : Board d.parcel} (hb : b.OK) {i : b.plan.Leaf}
    (ha : i.stand = .ahead) (v : Bool) :
    Portrait.On (D.Depth.D0 d.i.y.x) d.i.area (Office.eye d.i)
      (b.terrain.palette d.parcel.toll (i.seat.wing v)) d.parcel.air := by
  have g : Portrait.On (D.Depth.D0 d.i.y.x) d.i.area (Office.eye d.i)
      (d.parcel.full.terrain.palette d.parcel.toll ((hb.leaf i).seat.wing v)) d.parcel.air := by
    rw [terrain_eq]
    exact Earlier.terrain_pull (p := d.parcel.full.plan) (v := d.folder)
      h (Toll.base_thin _) rfl (fun j _ => Office.geo d.i j) false d.slide_reindexes
      ((hb.leaf i).lt_guest_iff.mpr ha)
  rw [Crown.Terrain.palette_pen] at g ⊢
  exact g

abbrev diploma := Diploma d.parcel.full.plan d.parcel.mileage d.parcel.toll
  (broad d.parcel.toll) d.folder (fun j _ => Office.geo d.i j)

/-- The maximal board qualifies, using the specialized portfolios. -/
theorem certified [Tabs.Theory] [Pen.Glass.Theory] (h : d.diploma) :
    d.parcel.full.terrain.Firm d.parcel.mileage d.parcel.toll d.parcel.air ∧
    d.parcel.full.terrain.Aura d.parcel.toll ∧
    d.parcel.full.terrain.Deserves d.parcel.mileage d.parcel.toll := by
  rw [terrain_eq]
  exact ⟨
    (h.firm (Toll.base_thin _).balanced (iso_valid _)).pull _ _
      (fun _ => point_mild) d.slide_reindexes,
    h.aura.pull _ _ (fun _ => point_mild),
    h.deserves.pull _ _ (fun _ => point_mild) d.charge_nonneg⟩

end

/-! ### Matching the guest -/

section
open Rotate

variable [Migration]

/-- Qualifications for symmetry: credible guest issue; inherited
time periods are integral multiples of 2π. -/
def aligned : Prop :=
  d.i.Credible ∧ IntK d.parcel.group.f⁻¹ ∧ 0 < d.parcel.group.f

omit [Migration] in
theorem price_le_tag : d.parcel.y.x * c 160 ≤ d.i.priceTag := by
  change _ ≤ d.parcel.y.f * (db d.parcel.y.menu * 10 ^ 6)
  yearprice []

/-- The supplied visitor matches across lattice jumps. -/
theorem pairs (h : d.aligned) (star : Bool) ⦃v v' t z⦄
    (hj : d.parcel.group.Jump v v' t z) :
    d.visitor.Pairs ⟨.az t z, star⟩ v v' := by
  let i : Rotate.Iso := .az t z
  refine ⟨_, _, Migration.seed h.1 t z star 0 0 0 0 ?_ ?_,
    Migration.pilot h.1 t z star _ _ 1 _ _ (fun _ _ _ _ => trivial)
      (fun _ _ _ _ => trivial) Set.Subset.rfl ?_ (.inl rfl)⟩
  · simpa only [add_zero, sub_zero, ← mul_div_assoc, inv_mul_cancel_left₀ h.2.2.ne'] using
      h.2.1.mul hj.round.fast
  · rw [add_zero, sub_zero]; exact hj.axial
  · intro x hx
    simp only [zone, Map.lift, Set.mem_ofPred_eq, one_smul]
    exact i.exactPrice_m_mulVec.mpr hx

theorem fixed (h : d.aligned) (U : Set K4) (hU : Avg.Wide d.i.priceTag U)
    (hm : ∀ x y, x ∈ U → Office.move d.i x y → y ∈ U)
    (c : K) (hc : 0 < c) (he : ExactPrice 0 c) (v) :
    PilotMatch .ident U (Visitor.over U) c false zone zone
      (d.visitor.pilot v) (d.visitor.pilot v) := by
  rw [show Map.ident = ⟨Iso.az 0 0, false⟩ by rw [Iso.az_zero]; rfl]
  refine Migration.pilot h.1 0 0 false _ _ _ _ _ hU hm (fun _ hx => hx.2) ?_
    (.inr ⟨hc, he, fun _ hz => hz.2⟩)
  intro x hx
  simp only [Map.lift, zone, Set.mem_ofPred_eq, Iso.az_zero, Iso.m_ident, Matrix.one_mulVec]
  simpa using he.smul hx.2

/-- Qualification for static accounts through activation. -/
theorem folio [Broker] (h : d.aligned) (hl : d.parcel.mileage.Long) :
    d.visitor.FolioReady := by
  have p := h.1.priceList
  have fee : d.i.fee ≤ d.parcel.world.w :=
    d.i.fee_le.trans (hl.2.ge.trans (by change d.parcel.z.x ≤ d.parcel.z.x * c 191; yearprice []))
  constructor
  · intro v c hc he
    have u := d.fixed h Set.univ (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) c hc he v
    simpa [Visitor.over, zone] using u
  · intro v
    apply p.lit fee
    intro x hx y hy
    have hd : High 0 (y.2 - x.2) := (High.snd hy).mono <|
      le_trans (by yearprice []) d.price_le_tag
    change ExactPrice 0 x.2 at hx
    change ExactPrice 0 y.2
    simpa only [add_sub_cancel] using hx.add hd
  · intro v j U hu hc
    have hU : Avg.Wide d.i.priceTag U := fun _ hx _ hy =>
      hu _ hx (disc_anti (le_trans (by yearprice []) d.price_le_tag) hy)
    exact p.recovery 0 0 fee hU hc

end

/-! ### Entreating a rider -/

abbrev board (n a : Finset Year.Cell) : Board d.parcel := .long n a

/-- Hiring checklist, even though the book can vary.
This is why we don't need to know in advance e.g. which
pens remain when the visitor will be used. -/
theorem wallet [ArcTheory] (ht : d.timely)
    (p : d.i.PriceList)
    {n a j l A book}
    (hb : (d.board n a).Admit j l A book) :
    d.i.Wallet ((d.board n a).agency j l A) rfl book where
  year := rfl
  long := hb.horizon.long
  charge := by
    change d.parcel.y.x * c 69 ≤ d.parcel.y.charge
    yearprice []
  rent := by
    change d.parcel.y.aim j 130000 ≤ d.parcel.y.x * d.parcel.y.menu.v 215
    yearprice []
  guest _ _ _ := rfl
  ether f hf := by
    obtain ⟨_, h, mem, _⟩ := p.haze
    have hw : Mic.width d.i ≤ 1000 * d.parcel.toll.charge := by
      change d.parcel.y.x * c 66 ≤ 1000 * d.parcel.y.charge
      yearprice []
    rw [mem, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact hb.vapor _ (h.width_χ.mono' hw).pre_snd
    · exact hb.vapor _ (h.width_s.mono' hw).pre_snd
  wax f hf := by
    have hw : d.i.y.x * c 68 ≤ 1000 * d.parcel.toll.charge := by
      change d.parcel.y.x * c 68 ≤ 1000 * d.parcel.y.charge
      yearprice []
    exact hb.booked.air (fun _ z => f z.2)
      ⟨fun _ _ => rfl, fun _ => (hf.uniform.mono' hw).pre_snd⟩
  basis j _ := hb.birth j
  portrait i v ha :=
    have hw : D.Depth.D0 d.i.y.x ≤ d.parcel.y.x * c 160 := by
      change D.Depth.D0 d.parcel.y.x ≤ _
      yearprice []
    Portrait.mono (d.portrait ht hb.ok ha v) (fun _ hg => hg) (hw.trans d.price_le_tag)
      Set.Subset.rfl (fun _ _ _ _ => Set.Subset.rfl) le_rfl

omit [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head] [D.E.Size] [Office] in
theorem zero_wind : d.i.Wind (β := ℕ) (ρ := Unit) 0 where
  uniform _ := .const 0
  move _ {_ _} _ := by simp

/-- Agreement with nominal in the occupancy region. -/
abbrev near : Prop :=
  ∀ v x, x ∈ d.i.area → d.parcel.nomAhead v x = d.i.ann.gCart x

/-- Though working with the issue from y, we use agreement with
the z nominal: gives warmth with room to spare. -/
theorem warm (hq : d.near) (hl : d.parcel.mileage.Long) {w g}
    (h : d.parcel.Sound w g) (v) : d.i.warm (g.cx v) := by
  have hw : d.i.y.f ≤ d.parcel.z.tol :=
    hl.2.ge.trans (by change d.parcel.z.x ≤ _; yearprice [])
  intro x hx j k
  have a := ((h.ahead v x).mono hw).entry j k
  rw [hq v x hx, Matrix.sub_apply] at a
  have b := a.ofK
  rw [KC.ofK_sub] at b
  exact b

open Rotate in
/-- On any admissible board we can hire for this issue. -/
theorem qualified [ArcTheory] [Migration] [Broker] (h : d.aligned) (ht : d.timely) (hq : d.near) :
    d.visitor.Ready where
  jump := d.pairs h false
  star v := by
    simpa only [Iso.az_zero] using d.pairs h true (v := v) .refl
  restrict v U hU hm :=
    d.fixed h U (fun x hx _ hx' => hU x hx (disc_anti d.price_le_tag hx'))
      hm 1 one_pos .one v
  wage _ j := by
    have hw : minimum d.parcel.y ≤ d.i.salary := by
      change _ ≤ d.parcel.y.f * d.parcel.y.menu.v 233.80 / 2
      yearprice []
    exact (h.1.priceList.salary 0 0 j).mono hw
  work := by
    intro now ahead j l A _ book hb
    refine ⟨_, Broker.ready h.1 hb.licensed hb.booked
      (d.wallet ht h.1.priceList hb) d.zero_wind _,
      ?_, fun _ => rfl, fun _ _ => rfl, fun _ hg _ => d.warm hq hb.horizon.long hg _⟩
    change _ ≤ d.parcel.y.x * d.parcel.y.menu.v 220
    yearprice []

end Depot
end

section

open ZoomCalc D.G Passport Credit Stage Stage.Scenario Warden Hearth

/-! ### Velocity of the guest waves

The chords used by the guest have zero null-form residual against
the nominal, since we are within its exact annular region and they
are velocity-null there.
-/

section
open D.Geo DSL Stave Wing
open scoped Matrix

variable [Zoom]

private theorem null_of_pose {r : Gear} {g} {f : Wing K} {a}
    (q : f.Pose r g 0 a) (hp : f.Plain) :
    let d := difZ f.chart.pos a (0, 1)
    d ⬝ᵥ (g (f.chart.pos a) *ᵥ d) = 0 := by
  have hh : ∀ z a, f.hit z a = f.chart.pos a :=
    fun z a => by simp [hit, Wing.enter, hp.skew]
  have hu : unit 3 = ((0, 1) : Coord K) := Prod.ext (by ext j; fin_cases j <;> rfl) rfl
  have hd : (fun i => f.frame 0 0 a i 3) = difZ f.chart.pos a (0, 1) := by
    refine (funext (Factory.pose_frame_last q)).trans ?_
    unfold Wing.jac
    apply difZ_congr_line
    apply Filter.Eventually.of_forall
    intro s
    rw [hh, direction, hu]
    rfl
  have h := q.rosen 3
  rw [Wing.metric, hh, mul_assoc, Matrix.mul_apply,
    ite_eq_right (by decide : (3 : Fin 4) ≠ 0)] at h
  rw [← hd]
  exact h

open Credit.Head D.G.Head
variable [Request] [Design] [Forecast] [ChartTheory] [D.E.Size]
variable [Maker] [Office] [Camera] [Flute] [Company] [D.G.Calendar]

private theorem wind_null {i : Issue} (hi : i.Credible)
    {g : K4 → M4} (hg : ∀ x ∈ i.area, g x = i.ann.gCart x)
    (e : Seat) (u : Coord K) (hu : Visible ((Office.geo i e).chart.light u)) :
    let w := Office.geo i e
    let d := difZ w.chart.pos u (0, 1)
    d ⬝ᵥ (g (w.chart.pos u) *ᵥ d) = 0 := by
  obtain ⟨a, s⟩ := D.G.Calendar.launch i.y i.concert hi.ready rfl
  let h := i.east e
  let c := Wx.chord _ _ a h
  have v := s.valid h.band
  rw [Company.geo] at hu ⊢
  dsimp only [Issue.chord] at hu ⊢
  rw [hg _ (s.stage.lamp h _ ⟨u, hu.pos, rfl⟩)]
  have ew : i.roll.wing h = c.wing := congrArg _ (s.stage.spindle h)
  rw [ew] at hu ⊢
  have hf := v.fits h.seat
  have ht := v.tuned h.seat
  have l : c.wing.Legal _ c.model := ht.legal hf fun _ _ => rfl
  have r := null_of_pose (l.pose (by simp [Gear.portal, hf.tiled]) (visible_iff.mp hu)) ht.plain
  dsimp only [Coil.model] at r
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at r
  exact (mul_eq_zero.mp r).resolve_left (pow_ne_zero _
    (div_ne_zero one_ne_zero hi.regular.pocketUnit_pos.ne'))

end

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable [RSky.Lamp] [Cast] [NomNow] [NomNext] [D.E.Size] [Office]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

/-- Specialize the planner parcel data to today's portfolios. -/
def fleet (ψ : K4 → K4) : Depot := ⟨current, ahead, ψ⟩

variable {ψ : K4 → K4}

namespace Fleet
local notation "p" => Depot.parcel (fleet ψ)

/-! ### Backgrounds -/

theorem cold (v x) (hx : hall.Scan (y).X 0.03 x) : x ∈ (p).cold v := by
  intro ε hε
  let w := mon (D.Depth.W (y).x)
  have ec : Hall.collar (y).X = w := by
    have mp (a : ℝ) (n : ℕ) : mon (a * n) = mon a ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, mon_add, ih, pow_succ]
    change (((mon (-(y).x)) ^ c 63)⁻¹) ^ 2 = mon (2 * ((y).x * c 63))
    rw [← mp, ← mon_neg, neg_mul, neg_neg, sq, two_mul, mon_add]
  change (1e-7 - K.real ε) * w ≤ hall.level x
  refine le_trans ?_ hx.1
  rw [Hall.front, ec, mul_div_assoc', mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (mon_pos _).le
  have h : (0 : K) < K.real ε := (map_zero K.real) ▸ K.real_strictMono hε
  exact le_trans (sub_le_self _ h.le) (by norm_num)

theorem width_rate : mapWidth current ≤ (p).dawn := by
  change (y).x * c 90 ≤ Coat.width (y).year
  eprice []

theorem now_of_paid {w r g}
    (h : Paid w hall (y).time venue r g) (hw : w ≤ Coat.width (y).year)
    (close : ∀ v x, Price (y).year.tol (g v x - NomNow.g v x)) :
    (p).SoundNow (p).dawn g where
  healthy := h.healthy
  width := h.width.mono' hw
  turns _ _ _ _ hj _ := wage_nomMatch h.toGross hj.round hj.axial trivial
  now := close

theorem now [Archive] [Now] : (p).SoundNow (p).dawn (p).nom :=
  now_of_paid (g := NomNow.g) Now.paid (by eprice [])
    (fun _ _ => by rw [sub_self]; exact Price.zero)

section
variable [TrayBed] [Next]

theorem near : (fleet ψ).near :=
  fun v x hx => Next.near v x ((near_guest (i := 0) hx).trans
    (le_mul_of_one_le_left (waist_pos 0).le (by norm_num)))

variable [Home] [Tray]

theorem later : (p).SoundNow (p).dawn (p).nomAhead :=
  now_of_paid Next.paid (by eprice []) (fun v => (banked_nom_next v).now)

/-- In range against both nominals. -/
theorem root [MixBed] [Mix] : (p).Sound (p).y.B0 MixBed.g := by
  have fee : Coat.width (y).year ≤ (y).year.B0 := by eprice []
  apply Parcel.Sound.mono _ fee
  exact ⟨now_of_paid Mix.paid (by eprice []) (fun v => (banked_mix v).now),
    fun v => (banked_mix v).next⟩

end

theorem long : (p).mileage.Long :=
  ⟨Desk.menu_next 0, by
    change Desk.fw 0 = Desk.xw 0 * (Desk.menu 0).ratio
    rw [Desk.fw_eq, Desk.stride, Desk.Compact.compact]⟩

/-! ### Ink at dawn -/

theorem stock [CoatStore] [TrayCoat] [ClaspTray] [Relay.Loom] [ClaspDrive] :
    (p).Stocked TrayCoat.f where
  ready a ha := ClaspTray.pre.ready a ha 0
  moves a ha v v' t θ hj lane e σ r x := by
    rw [az_pos, shiftT]
    have h := ClaspTray.pre.round a ha v _ _ hj.round lane e σ r (AxK.rot θ x)
    rw [add_sub_cancel] at h
    exact h.trans (ClaspTray.pre.spin a ha v θ hj.axial lane e σ r x)
  reserve a ha v lane h e σ :=
    congrFun (congrFun (ClaspDrive.pre.reserve a ha v lane h.1 h.2) e) σ

/-! ### Scenery qualification -/

theorem aligned [Forecast.Ready] (h : current.filmIssue.Credible) : (fleet ψ).aligned :=
  let t := Calendar.timing Calendar.today
  ⟨h, t.inherited_int, t.inherited_pos⟩

variable [Archive] [Now] [TrayBed] [Home] [Tray] [FrontTheory]
variable [Relay.Loom] [Pen.Press] [D.G.Maker]

open Hall.TestRender in
/-- Apron on the full display region. -/
theorem exhibit_price [Warden.Entry] [RawTheory] [Cal.ZoomTheory] [T.Fill.Entry]
    [Pen.Chief] [TrayPlate] [TrayCoat] [Receipt]
    (v x) (hx : x ∈ exhibit current) :
    Price (p).y.tol (Raw.E (p).Λ ((p).nom.cx v) x) := by
  change Price _ (Raw.E (hall.lam : KC) (fun u => (NomNow.g v u).map KC.ofK) x)
  rw [Raw.Plain.E_map _ ⟨_, (nom_width v).hol x⟩ (Now.paid.healthy v x).det_neg,
    Raw.Plain.price_iff]
  have m := FrontTheory.conditions.margin Calendar.today
  apply nominal_apron v m.toSound lambda_price
  rcases hx with s | c
  · right
    apply Receipt.bare_density
    have h : (0.005 : K) ≤ 0.006 := by norm_num
    exact ⟨((front_strictMono m.X_pos).monotone h).trans s.1,
      fun l => (s.2 l).trans ((rim_strictAnti m.X_pos).antitone h)⟩
  · left; exact c

variable [Next] [ArcTheory] [Tabs.Theory] [Pen.Glass.Theory] [Still] [Cover]
variable [DSL.ChartTheory] [D.Geo.Camera] [D.G.Head.Flute] [Company] [D.G.Calendar]

/-- Nominal backgrounds, symmetry requirements, and other geometry
through the parcels. -/
theorem horizon (hw : Wraps current ψ)
    (d : (fleet ψ).diploma)
    (cell : ∀ i, (p).CellTurns i)
    (hi : current.filmIssue.Credible) :
    (p).Horizon := by
  obtain ⟨firm, aura, deserves⟩ := (fleet ψ).certified d
  have r := width_rate (ψ := ψ)
  have ng := neg_le_neg r
  have g := Cover.get.group
  exact {
    long := long
    lambda := lambda_price
    colors := by
      change 65536 ≤ c 50
      exact_mod_cast (show (65536 : ℝ) ≤ c 50 by eprice [])
    firm, aura, deserves
    nom := now
    ahead := later
    winds := by
      intro e v u hu
      have he : ∀ x ∈ current.filmIssue.area, (p).nom v x = hall.ann.gCart x :=
        fun _ hx => nom_band v (by decide) (near_guest (i := 0) hx)
      exact (congrArg (Price _) (wind_null hi he e u hu)).mpr Price.zero
    group := { g with fast := g.fast.mono ng, slow := g.slow.mono ng, mz := g.mz.mono ng }
    cell
    map := hw.width.mono' r
    map_fee := fun x u hu => (hw.fee x u hu).mono ng
    map_jump := fun _ _ _ _ hj => hw.shift hj.axial
  }

end Fleet
end

/-! ### Camp license -/

section
open ZoomCalc D.G Passport Credit Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable [RSky.Lamp] [Cast] [NomNow] [NomNext] [D.E.Size] [Office]
variable [Relay.Loom] [Pen.Press] [TrayCoat] [Still]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

section

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Scenery parameters. -/
structure Camp where
  map : K4 → K4
  plan : Year.Rank → Incidence.Plan

variable (s : Camp)

abbrev Camp.geo := (troupe current ahead s.plan).toGeography
abbrev Camp.p := (fleet s.map).parcel
abbrev Camp.r := (fleet s.map).visitor
abbrev Camp.scene := s.geo.scene s.p

/-- Camp authorized for a savings claim, with a quiet reservation. -/
structure Camp.License : Prop where
  brief : Act.Brief s.geo s.p s.r TrayCoat.f
  visitor : s.r.FolioReady
  quiet (v x) : x ∈ Still.calm v → s.scene.Quiet v x

end

/-- We can license for activation keeping certain places quiet. -/
class Armada : Prop where
  camp [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : ∃ s : Camp, s.License

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

namespace Camp

variable (s : Camp)

omit [TrayCoat] [Still] [D.E.Size] [Office] in
theorem scan {x} (h : x ∈ s.geo.scan 0.03) : hall.Scan (y).X 0.03 x := by
  change hall.Scan (y).X (K.real 0.03) _ at h
  rwa [Act.map_ofScientific] at h

omit [TrayCoat] [Still] [D.E.Size] [Office] in
theorem test_height {j v x} (h : x ∈ s.geo.test j v) :
    current.through ((j.val : ℤ) - 1) v x ≤ 0.96 := by
  simpa only [Act.map_ofScientific] using! bound_off_patch h.2

omit [Still] in
/-- In the parts where we have a job, the hard programs are
still quiet along the rulings, in the required part of
the canvas. -/
private theorem pale [ArcTheory] [ClaspDrive] [Stave.Theory] [Stave.ShadeTheory]
    (h : s.p.Horizon) (ink : s.p.Stocked TrayCoat.f) (pl : s.scene.Verdict)
    (i) (hi : i ∈ s.p.now) (v x) (hx : x ∈ s.geo.test i.rank v) (q : ℝ) :
    (s.p.snap i v).Pale q (TrayCoat.f v i) (s.p.drum i) x where
  clean := by
    rintro e r a rfl hf
    exact le_trans (by norm_num) (Act.canvas_now pl h hi hf hx)
  test := by
    rintro e r a rfl hf l hl t
    have clean := Act.canvas_now pl h hi hf hx
    constructor
    · have pos := ((h.now_cell hi).quality.wing e).chart.pos
      let row (b : K × K × K4) := TrayCoat.f b.2.1 i l e t (b.1, b.2.2)
      have hr (p) : HolAt row p := by
        refine ⟨max s.p.y.uThin (Coat.width s.p.y), ((ink.ready i hi).hol l e t p).mono ?_⟩
        rw [disc_prod]
        exact Set.prod_mono (disc_anti (le_max_left ..)) (disc_anti (le_max_right ..))
      exact (hr _).comp ((HolAt.const r).pair ((HolAt.const v).pair
        (HolAt.comp ⟨_, pos.hol _⟩
          ((HolAt.const (fun _ => v)).pair ((HolAt.const a.1).pair .id)))))
    · have dz : difZ ((s.p.snap i v).drive (TrayCoat.f v i) l e t r a.1) a.2 1 = 0 :=
        ClaspDrive.pre.silent i hi v e r a hf (s.scan hx.1) (s.test_height hx)
          (le_trans (by norm_num) clean) l hl t
      rw [dz, mul_zero]
      exact Price.zero

omit [Still] [TrayCoat] [Pen.Press] in
private theorem turns [Rotate.GlassTheory] [Current] [Future] [ArcTheory] :
    ∀ i, s.p.CellTurns i := by
  rintro ⟨stand, cell, mem⟩ v v' t a h
  cases stand
  · exact Future.lite.cell mem h.round h.axial
  · exact Current.get.cell mem h.round h.axial

end Camp
end

/-! ### Qualification -/

open Warden

variable [Archive] [Now] [TrayBed] [Home] [Tray] [FrontTheory] [Warden.Entry] [Next]
variable [RawTheory] [Cal.ZoomTheory] [T.Fill.Entry] [Pen.Chief] [Maker]
variable [TrayPlate] [Receipt] [CoatStore] [ClaspTray] [ClaspDrive]
variable [ArcTheory] [DSL.ChartTheory] [Stave.Theory] [Stave.ShadeTheory]
variable [Tabs.Theory] [Pen.Glass.Theory] [Rotate.GlassTheory] [D.Geo.Camera]
variable [Head.Flute] [Company] [D.G.Calendar] [Migration]
variable [Current] [Future] [Cover]
variable [Forecast.Ready] [Gallery] [NextGallery] [Broker]

theorem makeArmada : Armada where
  camp := by
    intro _ _ _ _ _
    obtain ⟨ψ, hw⟩ := Cover.get.wrap
    obtain ⟨plan, pl, quiet⟩ := Cover.get.plan
    let s : Camp := ⟨ψ, plan⟩
    have hi := Gallery.get.credible
    have al : (fleet ψ).aligned := Fleet.aligned hi
    have d : (fleet ψ).diploma := {
      year := fun stand _ => by cases stand <;> rfl
      valid := by
        intro stand
        cases stand
        · exact Future.lite.valid
        · exact Current.get.valid
      after := Future.after
      guest := Gallery.get.welcome.guest
      beats := Gallery.get.welcome.beats
    }
    have h : s.p.Horizon := Fleet.horizon hw d s.turns hi
    have ink : s.p.Stocked _ := Fleet.stock
    have m := FrontTheory.conditions.margin Calendar.today
    have move : ∀ v x t, s.p.move v x t → Passport.move current v x t :=
      fun _ _ _ hm => (Gallery.get.step hm).wisp
    refine ⟨s, ?_, (fleet ψ).folio al Fleet.long, quiet⟩
    exact {
      horizon := h
      ready := (fleet ψ).qualified al NextGallery.earlier Fleet.near
      stocked := ink
      margin := m
      verdict := pl.verdict
      coverage := pl.coverage
      safe := by
        intro j
        exact
          ⟨fun u hu _ _ _ hm => (pl.safe j).1 u hu (move _ _ _ hm),
           fun u hu _ _ _ hm => (pl.safe j).2 u hu (move _ _ _ hm)⟩
      cold := fun v x hx => Fleet.cold v x (s.scan hx.1)
      invertible := by
        intro x hx
        have hf : 0 < Hall.front (y).X 0.03 := by
          have := m.X_pos
          unfold Hall.front Hall.collar
          positivity
        have r := hw.regular x (.inr (.inl (hf.trans_le (s.scan hx).1)))
        have fee : (y).x * c 90 ≤ (y).year.B0 := by eprice []
        exact ⟨r.1, r.2.mono (neg_le_neg fee)⟩
      bare := by
        intro c hc v _ _ _ lit
        exact Fleet.exhibit_price (ψ := ψ) v _ (pl.display c hc lit)
      pale := fun c hc v x hx => s.pale h ink pl.verdict c hc v x hx _
    }

end

/-!
## Earnings at the cut after peeling

Apply activation. For the earnings it is important to identify
both boundary rewards as actual static invoices.

including ADS breact locators.
-/

section

open ZoomCalc D.G Passport Credit Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable [RSky.Lamp] [Cast] [NomNow] [NomNext] [D.E.Size] [Office]
variable [Relay.Loom] [Pen.Press] [TrayCoat] [Still]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1
variable [Pen.Chief] [Maker] [MixBed] [PassPlate]

section

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Input bed and prize. -/
abbrev shot : Act.Shot := ⟨MixBed.g, mixPrize⟩

/-- Invoice criterion on an output prize. -/
abbrev Camp.ok (s : Camp) := Act.Validates s.p s.r TrayCoat.f ∅

/-- Successful activation at some licensed camp. -/
structure Harvest where
  s : Camp
  f : Film
  Q : Plate.Suite K
  license : s.License
  currency : Plate.Currency (y).year.B0 hall y PassPlate.p
  savings : Act.Savings s.geo s.p shot PassPlate.p
  rich : Act.Rich s.geo s.p s.ok shot PassPlate.p f Q
end

/-- Activation milestone. -/
class Acorn : Prop where
  get [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Nonempty Harvest

section
variable [Acorn]

@[no_expose] def harvest [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Harvest :=
  Classical.choice Acorn.get

@[instance_reducible] def makeBed : LastBed where
  g := harvest.f

@[instance_reducible] def makePlate : LastPlate where
  p := harvest.Q

end

/-! ### Recognition as actual invoices -/

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
variable [Foyer.Seal] [Foyer.ReceiptTheory]

omit [Relay.Loom] [Still] [PassPlate]
private theorem validates_mix [MixTab] (s : Camp) :
    Act.Validates s.p s.r TrayCoat.f s.p.now shot :=
  fun v => ⟨_, _, rfl, (MixTab.offer.invoice v).layer, _, _, MixTab.offer.film.frame v⟩

omit [MixBed] in
private theorem validates_last [LastBed] (s : Camp)
    (h : lastBundle.Quote id (y).time (z).year) :
    s.ok ⟨LastBed.g, lastPrize⟩ := by
  intro v
  have e : s.p.ledger s.r TrayCoat.f ∅ v = lastBundle.invoice v := by
    unfold Parcel.ledger Bundle.invoice Call.invoice
    rw [Invoice.Ledger.year_empty, Invoice.Ledger.year_empty]
    rfl
  rw [e]
  exact ⟨_, _, rfl, (h.invoice v).layer, _, _, h.film.frame v⟩

end

/-! ### Spending the two earnings to start the passes -/

open Warden

variable [TrayBed] [Next] [Home] [Tray] [Mix] [Plate.Theory]

section
variable [MixPlate] [RSky.Mark] [RSky.Polish]
variable [TrayPlate] [D.Tail.CapeHands] [Room.Far] [Plate.Loom] [Walnut]

open Hall.TestRender in
omit [Still] in
/-- Move to the Pass plate without losing the required earnings,
both prices. -/
private theorem savings [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (s : Camp) :
    Plate.Currency (y).year.B0 hall y PassPlate.p ∧
    Act.Savings s.geo s.p shot PassPlate.p := by
  have m := Plate.Loom.clad
  have k := RSky.Polish.passage
  have p := k.polished
  have c : Plate.Currency (y).year.B0 hall y PassPlate.p := {
    works := p.works.mono (by eprice [])
    graph_periods := p.graph_periods
    mix_periods := by simp only [p.mix]; exact m.mix_periods
    compact := by simp only [p.mix]; exact m.compact
  }
  have hi : (0.02 : K) ≤ 0.03 := by norm_num
  refine ⟨c, Fleet.root, ⟨c.works, fun hj => c.alike hj.round hj.axial⟩, ?_, ?_⟩
  · intro j v x hx
    have cost := paid_target (m.works.valid v) (p.works.valid v) (p.mix v) (k.paid v)
    have fit := Walnut.today v j x (scan_pull hi (s.scan hx.1)) (s.test_height hx)
    have stop := (cash (y).year j).trans (fee_sky _)
    have mul {r t : ℝ} (h : r ≤ t) := mul_le_mul_of_nonneg_right h (Rates.p_pos (y).year j).le
    rw [Act.reaches_iff, Act.map_ofScientific]
    refine (fit.change_plate ?_).mono (cone_anti hi) (mul (by norm_num))
    exact fun _ he _ =>
      (cost _ (exactPrice_unit he)).mono ((mul (by norm_num)).trans stop)
  · intro j v x hx off
    have seen := scan_pull hi (s.scan hx.1)
    have low : current.through 31 v x ≤ 0.96 := by
      simpa only [Act.map_ofScientific] using! bound_off_patch off
    have fit := Walnut.tomorrow v j x seen low
      (by simpa only [Act.map_ofScientific] using! bound_off_patch hx.2)
    rw [Act.reaches_iff, Act.map_ofScientific]
    refine (fit.change_plate ?_).mono (cone_anti hi) le_rfl
    intro ξ he _
    rw [k.target v x seen low ξ he, sub_self]
    exact Price.zero

theorem makeAcorn [Armada] [Act.Theory] [Foyer.Seal] [Foyer.ReceiptTheory] [MixTab] : Acorn where
  get := by
    intro _ _ _ _ _
    obtain ⟨s, license⟩ := Armada.camp
    obtain ⟨currency, save⟩ := savings s
    obtain ⟨f, Q, rich⟩ := Act.Theory.activate license.brief license.visitor save (validates_mix s)
    exact ⟨⟨s, f, Q, license, currency, save, rich⟩⟩

end

end

section
open ZoomCalc Filter

/-! ### Silence -/

section
variable [Zoom]

private theorem quiet_at {p : Plate K} {x : K4}
    (h : ∀ᶠ u in nhdsZ x, ∀ ξ, ξ ≠ 0 → p.S (u, ξ) = 0) :
    Act.Silent p x := by
  obtain ⟨a, h⟩ := mem_nhdsZ.mp h
  intro ξ hξ
  obtain ⟨b, hb⟩ := exists_low hξ
  refine mem_nhdsZ.mpr ⟨max a b, ?_⟩
  rintro ⟨u, η⟩ hz
  have k := mem_disc.mp hz
  refine h (mem_disc.mpr (k.fst.mono (le_max_left ..))) η ?_
  simpa only [Prod.snd_sub, add_sub_cancel] using (hb.add (k.snd.mono (le_max_right ..))).ne_zero

private theorem quiet_outside {x} {r : K} (hx : r < Hall.radius x) :
    ∀ᶠ u in nhdsZ x, r < Hall.radius u := by
  obtain ⟨a, h⟩ := exists_low (sub_pos.mpr hx).ne'
  refine mem_nhdsZ.mpr ⟨a+1, fun u hu => ?_⟩
  have k := ((Hall.radius_lip (mem_disc.mp hu).price).high (lt_add_one a)).abs_lt h
  rw [abs_of_pos (sub_pos.mpr hx)] at k
  change r < Hall.radius u
  linarith only [(abs_lt.mp k).1]

private theorem reserve_floor {a : Hall K} {X x} (m : a.Margin X x) :
    4.5 ≤ 5 - X⁻¹ := by
  have h := (m.X_exact.inv.price.high (by simpa only [neg_neg] using m.x_pos)).abs_lt
    (ExactPrice.real (by norm_num : (0.5 : ℝ) ≠ 0)).low
  rw [Act.map_ofScientific, abs_of_pos (by norm_num : (0 : K) < 0.5)] at h
  linarith only [(abs_lt.mp h).2]

end

/-! ### Accounting from the harvest -/

open ZoomCalc D.G Passport Credit Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable [RSky.Lamp] [Cast] [NomNow] [NomNext] [D.E.Size] [Office]
variable [Relay.Loom] [Pen.Press] [TrayCoat] [Still]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1
variable [Pen.Chief] [Maker] [MixBed] [PassPlate]

open Warden

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
namespace Harvest
variable (a : Harvest)

private theorem price (v x) :
    Price ((y).year.cheap 0 / 2) (a.f v x - MixBed.g v x) := by
  obtain ⟨u, h⟩ := a.rich.holds
  exact ((a.rich.trail u h).fee v x).bed

private theorem stays {v x} (h : x ∈ Still.calm v) : a.f v x = MixBed.g v x := by
  obtain ⟨u, hu⟩ := a.rich.holds
  exact (a.rich.trail u hu).still (a.license.quiet _ _ h)

private theorem quiet {v x} (h : x ∈ Still.calm v)
    (hz : ∀ᶠ u in nhdsZ x, ∀ ξ, ξ ≠ 0 → (PassPlate.p v).S (u, ξ) = 0)
    (ξ) (hξ : ξ ≠ 0) : (a.Q v).S (x, ξ) = 0 := by
  have k := a.rich.silent (a.license.quiet _ _ h) (quiet_at hz) ξ hξ
  obtain ⟨_, r⟩ := mem_nhdsZ.mp k
  exact r mem_disc_self

variable [Cover]

include a in
private theorem outer {v x} (h : 5 - (y).X⁻¹ ≤ Hall.radius x) : x ∈ Still.calm v :=
  Cover.get.outer v x ((reserve_floor a.license.brief.margin).trans h)

open Rotate in
private theorem gross [TrayBed] [Mix] :
    Gross ((y).x * c 160) hall (y).time venue (5 - (y).X⁻¹) a.f where
  width := a.rich.sound.width
  symm v x := (a.rich.sound.healthy v x).symm
  fake _ _ hx := (a.stays (a.outer hx)).trans (Mix.paid.fake _ _ hx)
  time := by
    intro s t hr v x
    have j : a.s.p.group.Jump v (v+s) t 0 := ⟨by simpa using! hr, by simp⟩
    simpa [Iso.pos_az_shift] using a.rich.sound.turns j x
  axial := by
    intro r hz v x
    have j : a.s.p.group.Jump v v 0 r := ⟨by rw [sub_self]; exact .zero, hz⟩
    simpa only [az_pos, AxK.shiftT, az_mat, ktx_ksp, add_zero] using a.rich.sound.turns j x

private theorem peeled : Plate.Peeled hall y PassPlate.p a.Q where
  works := a.rich.plate.works
  graph := a.rich.turn.fixed
  mix_periods := Plate.periods_of_like fun _ _ _ _ hr ht => (a.rich.plate.period ⟨hr, ht⟩).1
  compact := by
    rintro v ⟨x, ξ⟩ hξ hx
    apply a.quiet _ _ ξ hξ
    · refine a.outer (le_trans ?_ hx.le)
      exact sub_le_sub_right (by norm_num : (5 : K) ≤ 6) _
    · exact (quiet_outside hx).mono fun _ hu _ he => a.currency.compact v _ he hu
  paid v := by
    have fee : (y).f * c 180 ≤ (y).year.cheap 0 / 2 := by eprice []
    exact (a.rich.turn.mix v).mono fee

end Harvest
end

attribute [local instance] makeBed makePlate

variable [Acorn] [TrayBed] [FrontTheory] [Warden.Entry] [Home] [Tray] [Mix] [Next]
variable [Foyer.Seal] [Foyer.ReceiptTheory] [TwoTable]

/-- The actual static invoice qualifies, so activation has earned
at our last prize. -/
private theorem unmask [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    harvest.s.ok ⟨harvest.f, lastPrize⟩ :=
  validates_last harvest.s
    (TwoTable.duo ⟨.inl rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩ rfl
      (last_ready harvest.rich.sound.width harvest.rich.sound.healthy harvest.price))

theorem makeServe [Cover] [Plate.Theory] : Serve where
  gross := harvest.gross
  healthy := harvest.rich.sound.healthy
  peeled := harvest.peeled
  price := harvest.price
  paid := harvest.rich.turn.mix
  earn v k x hx w := by
    have sc : x ∈ harvest.s.geo.scan 0.95 := by
      change hall.Scan (y).X (K.real 0.95) _
      rwa [Act.map_ofScientific]
    have off : x ∉ harvest.s.geo.shoal ((k.val : ℤ) - 1) 0.983 v := by
      intro h
      have e := (h 0.9825 (by norm_num)).trans w
      rw [Act.map_ofScientific] at e
      exact (not_le.mpr (by norm_num)) e
    have h := (harvest.rich.earned _ unmask).ahead k sc off
    rw [Act.reaches_iff, Act.map_ofScientific] at h
    exact h
  stays _ _ := harvest.stays
  quiet _ _ := harvest.quiet
  reserve v x hx h _ p le r := by
    have c := harvest.license
    have cap : p ≤ (z).year.cap := le.trans (by eprice [])
    have u : Act.Silent (PassPlate.p v) x :=
      quiet_at (mem_nhdsZ.mpr ⟨_, fun _ he => h _ he⟩)
    have g := harvest.rich.reserve (Act.Scene.sight c.brief.margin c.brief.verdict)
      harvest.savings (c.quiet _ _ hx) u unmask cap
    rw [Act.reaches_iff, Act.reaches_iff, Act.map_ofScientific, Act.map_ofScientific] at g
    exact g r

end

/-! ## Exit earnings -/

section
open Ultra ZoomCalc Stage Stage.Scenario Warden D.Tail

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [RSky.Lamp]
variable [T.Glide.Early] [Script] [Cast]
variable [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [Archive] [NomNext] [OutBed] [OutCoat] [Written]
variable [FrontTheory] [ExitTheory]
variable [Plate.Rules] [LastBed] [LastPlate] [OutPlate] [D.Tail.Canopy]

section
variable [Home] [CoatStore] [Foyer.Projector] [Foyer.Seal] [Foyer.Display]
variable [TrayBed] [Warden.Entry] [Next] [NextTable] [Keep] [ClaspOut] [ClaspSeal]

attribute [local instance] makeGlaze

theorem makeWash : Wash where
  link := out_link D.Tail.Canopy.warm

end

variable [Glaze] [Wash] [Forecast.Ready]
variable [Plate.Gallery] [Room.FarMark] [RSky.Mark] [Plate.Released]

theorem makeWrite : income.Write where
  done := by
    intro _ _ _ _ _
    have h : TuckHere := D.Tail.Canopy.tucked
    exact bank h ExitTheory.copy.through Wash.link Plate.Released.image.target

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.Bowl.makeReceipt SmoothBranching.ADS.Ext.Silo.Bowl.makeWalnut
  SmoothBranching.ADS.Ext.Silo.Bowl.makeArmada SmoothBranching.ADS.Ext.Silo.Bowl.makeAcorn
  SmoothBranching.ADS.Ext.Silo.Bowl.makeBed SmoothBranching.ADS.Ext.Silo.Bowl.makePlate SmoothBranching.ADS.Ext.Silo.Bowl.makeServe
  SmoothBranching.ADS.Ext.Silo.Bowl.makeWash SmoothBranching.ADS.Ext.Silo.Bowl.makeWrite

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl
