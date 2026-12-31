module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.View
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Fences
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Cape.Scepter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoicePremium
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Broker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerReceipt

/-!
# Waxing horizontally

Given the packet geometry, coat and invoice data available at an annual
station, check all the tests for waxing (including those for packet
trimming). The same criteria serve when the ledger is taken at a single
spectator slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Wax.Era
open scoped Doors XPay
open Ultra ZoomCalc Silo
open scoped Matrix
open Campaign.Smear

/-! ## Area of the guest packet

Unlike ordinary packets, it sets its temperature test directly on
a small area near the wake. There is also a notion of cold region
(which has to cover our flux-payoff zones).
-/

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Era}

namespace Calibrated
variable (k : e.Calibrated)
include k

theorem area {x} (hx : x ∈ G.area e.hall e.y) : |e.level x| ≤ 5 * e.W := by
  have q := hx.2 1 one_pos
  rw [map_one, show (4 : K) + 1 = 5 by norm_num, ← k.W_next] at q
  exact q

theorem cold {x} (hx : x ∈ e.J) : x ∈ G.cold e.hall e.y := by
  intro r hr
  rw [← k.W_next]
  have rp : 0 ≤ (K.real r : K) := by simpa only [map_zero] using K.real_strictMono.monotone hr.le
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ rp) k.W_pos.le)
  doors [k.lengths, in_J.mp hx]

end Calibrated

theorem Anchor.guest_warm (a : e.Anchor) {g : Bed}
    (h : ∀ v x, |e.level x| ≤ 5 * e.W → Price e.y.f (g v x - e.nom v x))
    (v : K) : G.Warm e.hall e.y (Call.tint (g v)) := by
  intro x hx
  have small := a.area hx
  rw [← a.quiet v x (small.trans (by doors [a.lengths]))]
  intro i j
  have z := ((h v x small).entry i j).ofK
  rw [Matrix.sub_apply, KC.ofK_sub] at z
  exact z

theorem Anchor.warm_skin (a : e.Anchor) {g} (s : e.Skin g) (v) :
    G.Warm e.hall e.y (Call.tint (g v)) :=
  a.guest_warm (fun v x hx =>
    (s.high v x ⟨by
      exact (show -0.5 * e.u ≤ -(5 * e.W) by
        rw [neg_mul]; exact neg_le_neg (by doors [a.lengths])).trans (abs_le.mp hx).1,
      (abs_le.mp hx).2.trans (by doors [a.lengths])⟩).mono (by gilt e)) v

/-! ## Years and tolerances -/

private theorem priceTag (e : Era) : Scope.width e.y ≤ e.issue.priceTag := by gilt e

theorem wd_limit (e : Era) : e.wd ≤ Bundle.limit e.y.year false := by
  change _ ≤ e.y.x * c 100
  gilt e

theorem Calibrated.tolerant (k : e.Calibrated) : e.y.year.tol ≤ e.bridge := by
  change e.y.x * c 180 ≤ _
  unfold bridge
  split <;> ogive e k

theorem Calibrated.nomwidth (k : e.Calibrated) : e.nomwidth ≤ e.wd := by
  unfold Era.nomwidth
  split
  · gilt e
  · xpay k.ycut.old_pos [k.ycut.rate, e.wd_range]

/-! ## Conditions on the coat

There's both regularity and clearance: exact silence for ordinary
solo rows on the retained packets, and exact clearance of
transactions on ruling samples through the fine aperture.
-/

section
variable [D.E.Size] [G.Office]

def Sheltered (e : Era) : Prop :=
  ∀ ⦃x y⦄, G.Office.move e.issue x y → x ∈ e.V → y ∈ e.V

theorem Calibrated.sheltered (k : e.Calibrated)
    (m : ∀ x y, G.Office.move e.issue x y →
      e.level y ≤ 10 * e.y.nextDial.W ∧
      (e.level y ≤ 0.19e-6 * e.y.nextDial.W → e.level x ≤ e.level y) ∧
      (e.Aperture 240 y → e.Aperture 240 x)) :
    e.Sheltered := by
  intro x y walk hx
  obtain ⟨⟨base, _⟩, out⟩ := in_V.mp hx
  obtain ⟨high, low, sector⟩ := m x y walk
  rw [← k.W_next] at high low
  refine in_V.mpr ⟨⟨?_, by doors [k.lengths, high]⟩, fun ap => out (sector ap)⟩
  rcases le_total (e.level y) (0.19e-6 * e.W) with l|l
  · doors [base, low l]
  · doors [k.lengths, l]

end

variable [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine]

structure Clothed (e : Era) : Prop where
  ready (a) : a ∈ e.active →
    Coat.Ready e.staff e.y.year (e.stave 0 a).tiled (fun v => e.coat v a)
  silent (v a) : a ∈ e.retained →
    ∀ l : e.staff.Lane, e.staff.solo l = true → e.coat v a l = 0
  clear (v a) : a ∈ e.retained →
    ∀ (l : e.staff.Lane) i b, e.staff.solo l = false →
      let s := e.stave v a
      ∀ z ∈ Rotate.offsets s,
        ∀ x ∈ Rotate.Samples (e.y.year.pen a 20000) (Rotate.offsets s) e.V (s.wing i),
          e.coat v a l i b (z, x) = 0

section
variable [RawTheory] (a : e.Anchor) (c : e.Clothed)
include a c

variable [Warden.LowTheory]

/-- Both royal and stale quotes come with the ordinary clasp. -/
private theorem licensed {g : Bed} (guest : Bool)
    (gr : Warden.Gross e.wd e.hall e.y.time e.venue e.fake g)
    (pr : ∀ v x, Price e.bridge (g v x - e.nom v x))
    (w : guest = true → ∀ v, G.Warm e.hall e.y (Call.tint (g v))) :
    ({ e.royal g with guest }).Ready false where
  slow := fun _ => id
  fast := Finset.empty_subset _
  empty := fun h => nomatch h
  lambda := a.lam
  healthy := a.transfer gr pr
  width := gr.width.mono e.wd_limit
  coat := c.ready
  now _ v x := (pr v x).mono a.tolerant
  ahead _ v x := (pr v x).mono a.tolerant
  warm := w

private theorem authorized {g} (s : e.Skin g) : (e.royal g).Ready false :=
  licensed a c true s.gross s.price (fun _ => a.warm_skin s)

/-- The stale calculation has no warm-test duty. -/
private theorem outdated {p r} (t : e.Tender p r) : e.stale.Ready false :=
  licensed a c false t.gross t.price (fun h => nomatch h)

/-- One can always get a quote for the nominal bed. -/
private theorem funded : (e.royal e.nom).Ready false :=
  licensed a c true
    { a.gross with width := a.gross.width.mono a.nomwidth }
    (fun _ _ => by rw [sub_self]; exact Price.zero)
    (fun _ => a.guest_warm (fun _ _ _ => by rw [sub_self]; exact Price.zero))

end

/-! ## The tests involving one packet

For the universal trim (first, bronze pricing), only the rank-zero
packet is cheap enough to matter. For the finer price (in particular
gold), discarded packets can participate in no waves at all through
our narrower region, by the aperture. We'll use:

* this darkness for skipping the packet;
* region invariance, including for the retained packets, for gating;
* for recovery, also clearance of the retained packets (full canvas).
-/

open Scope

section
variable [Pen.Press] [Stave.Theory]

variable {a : Year.Cell} {v : K} (good : (e.panel v a).Good)
include good

private theorem pending (room : Room (width e.y) e.V)
    (fenced : ∀ i, Fenced ((e.stave v a).wing i) e.V) :
    (e.panel v a).Gated e.V ∧ Rotate.TrailSafe (e.stave v a) e.V := by
  have w : Room ((e.panel v a).w 0) e.V := room.mono (width_lt_pen _ _ _).le
  refine ⟨⟨w, good.ready.stable_of_fenced w fenced⟩, ?_⟩
  obtain ⟨_, r, lt⟩ := good.ready.footing
  intro i _ _ _ _
  exact (fenced i).trail w (r.pen i) lt

private theorem subdued (room : Room (width e.y) e.V)
    (dark : ∀ i, Dark ((e.stave v a).wing i) e.V) (r : ℝ) :
    (e.panel v a).Hushed e.V r ∧ (e.panel v a).Clean e.V r := by
  have w : Room ((e.panel v a).w 0) e.V := room.mono (width_lt_pen _ _ _).le
  constructor
  · intro i z x hx face
    exact (good.ready.not_face_of_dark w (dark i) hx face).elim
  refine ⟨w, fun x hx =>
    ⟨good.ready.clean_of_whole w (fun i => (dark i).whole) hx, ?_⟩⟩
  rintro i z b rfl face
  exact (good.ready.not_face_of_dark w (dark i) hx face).elim

private theorem cleared (c : e.Clothed) (ret : a ∈ e.retained) {S : Set K4}
    (room : Room (width e.y) S) (whole : ∀ i, Whole ((e.stave v a).wing i) S) (r : ℝ) :
    (e.panel v a).Clean S r := by
  have w : Room ((e.panel v a).w 0) S := room.mono (width_lt_pen _ _ _).le
  refine ⟨w, fun x hx => ⟨good.ready.clean_of_whole w whole hx, ?_⟩⟩
  intro i z b _ _ l h t
  have ink : (e.panel v a).ink l = 0 := c.silent v a ret l h
  rw [show (e.panel v a).snap.drive (e.panel v a).ink l i t z b.1 = (fun _ => 0) by
        unfold Pen.Snap.drive; rw [ink]; rfl, difZ_const, mul_zero]
  exact ⟨⟨0, Hol.const 0⟩, Price.zero⟩

end

/-! ## Where the operation can be carried out

* Footing, credentials of the tender and of the coat.
* The year is in fact an annual pose: the ledger has been specialized
  from that of the ordinary brochure (possibly trivially). At that
  brochure we have
  * packet geometry,
  * annual quotes,
  * the high tie between solutions in such geometry, even stale
    (without guest) vs with-guest.
* Guest credentials, and its movement through V.
-/

variable [Pen.Press] [Pen.Chief] [D.E.Size] [G.Office] [G.Maker]
variable [Relay.Loom] [Foyer.Seal]

abbrev brochure (e : Era) (l : K → Relay.Ledger K) : Brochure :=
  ⟨e.ticket, l⟩

structure Cruise (e : Era) : Prop where
  footing : e.Footing
  fake : e.fake ≤ 6
  flat (x) : 6 ≤ Hall.radius x → e.venue x = keta 4
  tender : e.Tender e.plain e.reach
  clothed : e.Clothed
  pose : ∃ l ν, (ν = id ∨ ∃ v, ν = fun _ => v) ∧ e.ledger = (fun v => l (ν v)) ∧
    View (e.brochure l) ∧ (∃ t, Foyer.Annual (e.brochure l) t e.z.year) ∧
    Cape.Scepter (e.brochure l)
  credible : e.issue.Credible
  sheltered : e.Sheltered

def Complete (e : Era) : Prop :=
  e.Base ∧ (e.Glows → e.Oracle → e.Filled)

/-! ## Recovery from purity -/

omit [Relay.Loom] [Foyer.Seal] in
private theorem recovers [Invoice.Guarantee] [RawTheory] [SkipTheory] [Peel.DirtyTheory] :
    e.Recovers := by
  intro g k ts i v p pay low
  have h := k.receipt v
  exact (h.div (ts.pure i h.valid) (ts.cal.spot_budget i) low).mono
    (le_min pay (le_add_of_nonneg_right h.ok.gain_pos.le))

/-! ## Billing -/

namespace Cruise
variable (k : e.Cruise)
include k

section

variable [RawTheory] [Warden.LowTheory]

private theorem permits {g} (s : e.Skin g) : (e.royal g).Ready false :=
  authorized k.footing.toAnchor k.clothed s

private theorem permits_old : e.stale.Ready false :=
  outdated k.footing.toAnchor k.clothed k.tender

/-- High-overlap lock from the annual scepter. -/
private theorem lock : e.Lock e.plain e.prize := by
  intro g s a lo hi tail v x hx
  obtain ⟨l, ν, ok, eqn, _, _, tie⟩ := k.pose
  have q : e.royal g = Cape.annual (e.brochure l) e.lam true ν e.coat g := by
    unfold royal
    rw [eqn]
  have p : e.stale = Cape.annual (e.brochure l) e.lam false ν e.coat e.g := by
    unfold stale
    rw [eqn]
  have eq : Prize.Tie e.lockRate x (e.prize g v) (e.plain v) := by
    rw [prize, plain, p, q]
    exact (tie.tie (v := v) (v' := v) (b := a) ok ok (q ▸ k.permits s) (p ▸ k.permits_old)
      (show 40 * e.a ≤ a by doors [k.footing.lengths, lo])
      (show a ≤ 0.10 * e.DL by doors [k.footing.lengths, hi])
      rfl (tail v) (.inl rfl) hx).mono (show e.lockRate ≤ 100 * e.topRate by gilt e)
  exact ⟨eq.E, eq.graph⟩

end

section

variable [Foyer.ReceiptTheory]

omit k [Relay.Loom] in
private theorem royalties {g ν t} (y : (e.royal g).Quote ν t e.z.year) : e.Paid g where
  real := y.real_E
  width := y.wide
  film := y.film
  receipt v := by
    have eq : (e.royal g).invoice v = e.fullLedger v := by
      rw [Bundle.invoice, Call.invoice, show (e.royal g).fast = ∅ from rfl,
        Invoice.Ledger.year_empty]
      rfl
    rw [← eq]
    exact y.invoice v

private theorem salary {g} (h : (e.royal g).Ready false) : e.Paid g := by
  obtain ⟨l, ν, ok, eqn, _, ⟨t, book⟩, _⟩ := k.pose
  have pose : (e.royal g).Form ν (e.brochure l) (e.brochure l) :=
    ⟨ok, rfl, rfl, congrFun eqn, congrFun eqn⟩
  exact royalties (book.long pose rfl rfl h)

variable [RawTheory] [Warden.LowTheory]

private theorem paid {g} (s : e.Skin g) : e.Paid g :=
  k.salary (k.permits s)

private theorem good (v a) (ha : a ∈ e.active) : (e.panel v a).Good := by
  have p := k.salary (funded k.footing.toAnchor k.clothed)
  exact ((full_valid (p.receipt v).valid).2 a ha).toGood

end

private theorem cal : e.Calibrated := k.footing.toCalibrated

private theorem view : View e.b := by
  obtain ⟨l, ν, _, eqn, view, _⟩ := k.pose
  unfold b
  rw [eqn]
  exact ⟨view.weather, fun a ha v => view.profile a ha (ν v),
    fun r p _ j _ lo hi ap v => view.through r p j lo hi ap (ν v)⟩

private theorem weather : Weather e.ann e.y := k.view.weather

private theorem room : Room (width e.y) e.V := k.cal.room_V k.weather

/-! ## Clearing the guest -/

private theorem guest_fee : e.issue.fee ≤ e.world.w := by
  ogive e k.cal

section
variable [G.Broker]

private theorem guest_gated : e.guest.Gated (e.spot .gold) e.V :=
  k.credible.priceList.firm (W := e.spot .gold) k.guest_fee k.cal.lam.ofK
    (k.room.mono e.priceTag) k.sheltered

private theorem guest_visible (i) : e.guest.Visible (e.spot i) :=
  k.credible.priceList.lit (W := e.spot i) k.guest_fee (k.cal.spot_width k.weather i e.priceTag)

private theorem guest_expensive : e.guest.Expensive e.basic := by
  have h : Price e.issue.salary (e.issue.receipt 0 0).seed :=
    k.credible.priceList.pay 0 0
  exact Raw.priceOn_of_price (h.mono (show e.basic ≤ e.issue.salary by gilt e))

private theorem guest_clean (i) : e.guest.Clean e.world (e.sector i) (e.premium i) :=
  k.credible.priceList.recovery 0 0 (W := e.world) k.guest_fee
    ((k.cal.sector_width k.weather i).mono e.priceTag)
    (fun _ hx => k.cal.cold (k.cal.sector_apron i hx.1).1) _

end

/-! ## Clearing the other packets and the price gate -/

private theorem gate : e.Gate e.reach := by
  intro v j x hx hj soft ap
  unfold clear at hx
  have hard : 9 ≤ e.reach v j x :=
    k.view.through .low (fun h => nomatch h) hj
      (show -0.64 * e.DL ≤ e.level x by
        rw [neg_mul]; exact le_trans (neg_nonpos.mpr (by doors [k.cal.lengths])) (by doors [hx, k.cal.lengths]))
      (show e.level x ≤ 0.99 * e.DL by doors [hx, k.cal.lengths])
      (ap.mono e.y.scale.Δ_pos.le (show 190 + 12 ≤ (230 : K) by norm_num)) v
  exact not_le_of_gt (by norm_num) (hard.trans soft)

private theorem threshold : Threshold e.y.dial e.baseline := by
  have hi : e.DL ≤ e.y.dial.Hdiam := k.weather.diam_le .low
  unfold baseline
  exact ⟨by doors [k.cal.lengths], by doors [hi, k.cal.lengths],
    .inl (show _ ≤ 1e-8 * e.a by doors [k.cal.lengths])⟩

section
variable (v : K) (a : Year.Cell) (ha : a ∈ e.active)
include ha

private theorem fences (i) : Fenced ((e.stave v a).wing i) e.V :=
  (k.view.profile a ha v i).fenced_outer k.weather k.threshold

private theorem whole (i) : Whole ((e.stave v a).wing i) e.V :=
  (k.view.profile a ha v i).whole_outer k.weather k.threshold

private theorem dark (drop : a ∉ e.retained) (i) : Dark ((e.stave v a).wing i) e.V :=
  (k.view.profile a ha v i).dark_outer k.weather
    (fun h => drop (e.mem_retained.mpr ⟨ha, .inl h⟩))
    (fun h => drop (e.mem_retained.mpr ⟨ha, .inr h⟩))

private theorem broad (rank : a.rank = 0) (i) : Whole ((e.stave v a).wing i) e.U := by
  obtain ⟨_, tide⟩ := (k.view.profile a ha v i).short (by rw [rank]; decide)
  have tier : (Geo.row a).tier = 0 := by
    rw [Geo.tier_row a (by rw [rank]; decide), rank]; rfl
  exact tide.whole_tier_zero tier k.threshold.pos.le

end

/-! ## Passage -/

variable [Stave.Theory] [Foyer.ReceiptTheory] [RawTheory] [Warden.LowTheory]

private theorem base : e.Base where
  anchor := k.footing.toAnchor
  fake := k.fake
  flat := k.flat
  tender := k.tender
  live := {
    room := k.room
    safe v a ret :=
      let ha := e.retained_sub ret
      (pending (k.good v a ha) k.room (k.fences v a ha)).2
    txn := k.clothed.clear
    move g := k.sheltered g }
  stale := k.permits_old
  ready := k.permits

variable [G.Broker]

private theorem tests : e.Tests where
  cal := k.cal
  weather := k.weather
  fenced v a ha := (pending (k.good v a ha) k.room (k.fences v a ha)).1
  hush v a ha drop := (subdued (k.good v a ha) k.room (k.dark v a ha drop) _).1
  clean v a ha := by
    by_cases ret : a ∈ e.retained
    · exact cleared (k.good v a ha) k.clothed ret k.room (k.whole v a ha) _
    · exact (subdued (k.good v a ha) k.room (k.dark v a ha ret) _).2
  pale v a ha rank :=
    cleared (k.good v a ha) k.clothed (e.mem_retained.mpr ⟨ha, .inl rank⟩) k.cal.room_U
      (k.broad v a ha rank) _
  guest_gated := k.guest_gated
  guest_visible := k.guest_visible
  guest_expensive := k.guest_expensive
  guest_clean := k.guest_clean

private theorem access : e.Access :=
  ⟨k.base, k.footing, k.tests, k.paid, k.lock, k.gate⟩

end Cruise

end Wax.Era
end

section
open Ultra ZoomCalc Silo

variable [Request] [Design] [Forecast] [Block] [Geo.Widget] [Relay.Press] [Relay.Loom]
variable [T.Disk.Engine] [Pen.Press] [Pen.Chief] [D.E.Size] [G.Office] [G.Maker] [Foyer.Seal]

class WaxKit : Prop where
  complete [Zoom] {e : Wax.Era} : e.Cruise → e.Complete

variable [ArcTheory] [Cal.ZoomTheory] [ElemTheory] [AxK.Theory]
variable [Plate.ShellTheory] [Plate.Theory] [Stave.Theory]
variable [RawTheory] [RawTune] [SkipTheory] [Peel.DirtyTheory] [Invoice.Guarantee]
variable [Campaign.SmearTheory] [VisorTheory]
variable [Warden.LowTheory] [Warden.RepairTheory] [Foyer.FrameTheory]
variable [G.Broker] [Foyer.ReceiptTheory]

theorem provideWaxKit : WaxKit where
  complete k := ⟨k.access.base, fun wx o => k.access.filled Wax.Era.recovers wx o⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.provideWaxKit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
