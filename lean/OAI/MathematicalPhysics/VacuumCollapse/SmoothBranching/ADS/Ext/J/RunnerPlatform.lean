module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerJunction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerToll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerRedoTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysWardFund
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerEyeEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Guarantee
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Advancing through the junction

Provider of `Junction`. ADS `dstations`, putting together:

* The solver room built on the final rack of the anchor feedback,
  with its quiet weld, via the bench.
* The principal junction solve to the first accuracy in silent mode,
  with its spectral certificate.
* The rescue using programs on the active studio, vacating arrears
  to high accuracy on recovery channels.
* Retrieval of both price tiers from the ingoing price, recovery, and
  the exact unchanged rear.
* Optical normalization on the station slab; for this we go back to
  the naked spine of the pilot rack and use the fabrication guarantee
  at the book returned by the solve.
* The outgoing spectral voucher and conjunction of plate conditions.
* The link to actual annulus data: slotting the station on today's
  placement and tomorrow's dial, using leased anchors and both studios.

We work first at a bench with abstract purse and explicit conditions,
then slot this in an actual scenario.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

noncomputable section

section
open scoped XPay

open ZoomCalc D

namespace Bench

open Basin

variable [Request] [Design] [Forecast] [Zoom]
variable {r : Purse} {u : Bench r}
  {G : Rest} {en : ℝ} {j : Metric}
  {b : Book} {v : Speed b}
  {g : MF} {w : Wind r.active}

/-! ## Re-opening the chamber -/

/-- Pair a post-recovery metric with the original program. We don't
use nonzero spectators in this step or later. -/
def retry (u : Bench r) (g : MF) : Wind r.active :=
  ⟨fun _ => g, u.lead.f⟩

theorem rescue [RawTheory] [RescueTheory]
    (entry : u.Entry)
    (t : u.c.Ticket u.s G en j)
    (load : u.c.LoaderTicket u.s)
    (book : b.Valid u.s)
    (speed : v.Valid u.s u.s.lastBand)
    (doze : u.c.Doze u.s G g)
    (sleep : u.c.Sleep u.s g)
    (cargo : u.c.Cargo u.s v (u.s.m.v 241.26) (0.343 * u.s.w) u.s.lastBand (g - u.lead.g 0))
    (dealer : u.c.Dealer u.s v u.allow) :
    ∃ w, u.c.Rescue u.s v u.allow (u.retry g) w := by
  obtain ⟨live, arrears⟩ := entry.restart (k := u.retry g) t rfl doze.wears sleep
  apply RescueTheory.game t load book speed dealer entry.lead live
  · have le : 0.70 * u.s.front ≤ 0.74 * u.s.front :=
      mul_le_mul_of_nonneg_right (by norm_num) (mon_pos _).le
    exact fun X hx => arrears X ⟨hx.1, hx.2.trans_left le⟩
  exact ⟨cargo, by rw [show (u.retry g).f = u.c.lead.f from rfl, sub_self]; exact .zero⟩

theorem stop
    (doze : u.c.Doze u.s G g)
    (res : u.c.Rescue u.s v u.allow (u.retry g) w) :
    u.Stop w := by
  refine ⟨res.live, ?_, res.tapped⟩
  intro X hx
  obtain ⟨a, b⟩ := res.same X (.inr hx)
  refine ⟨a.trans ?_, b⟩
  by_contra h
  exact hx ((doze.changes X h).2.mono (by xpay u.s.weight_pos []))

/-! ## Through to optics -/

theorem rear
    (entry : u.Entry)
    (done : u.Stop w) :
    r.SameOn u.lead w 0 (r.door (mon (u.s.fy (0.33 * u.s.w)))) := by
  obtain ⟨a, b⟩ := done.same_reef entry
  have sub : r.door (mon (u.s.fy (0.33 * u.s.w))) ⊆ r.door (reef u.s) :=
    Dial.door_anti (.of_le (smaller (Price.mon _) (ExactPrice.mon _).low
      (mon_pos _) (by xpay u.s.weight_pos [])).le)
  exact ⟨a.symm.mono sub, fun i => (b i).symm.mono sub⟩

theorem tier (s : Stage) :
    s.Tier (s.m.v 241.33) (0.341 * s.w) s.lastBand where
  count := by eprice []
  lower := by xpay s.weight_pos []
  upper := by xpay s.weight_pos []
  first := by xpay s.weight_pos []
  last := le_rfl

variable [Trainer.Neutral] {Λ : K} {ga nextGA : Metric} {rack : Anchor.Rack}
  {p : Plate K}

/-- Optical weld conditions, on the original pilot rack. Use the
post-rescue station accuracy; the optical slab is narrower than the
metric placement zone. -/
theorem requests [RoomTheory]
    (stage : u.Stand Λ ga nextGA G en j rack)
    (ride : Ride.Admission r u.pJ ga u.lead p)
    (entry : u.Entry)
    (t : u.c.Ticket u.s G en j)
    (book : b.Valid u.s)
    (wheel : ∀ t, Ray.Wheel u.s b t)
    (doze : u.c.Doze u.s G g)
    (res : u.c.Rescue u.s v u.allow (u.retry g) w)
    (cellar : u.c.Cellar u.s v (0.341 * u.s.w) (u.s.m.v 241.33)) :
    Eye.Requests u rack.spine b p w := by
  have view := stage.view
  have axis : rack.spot.pJ = u.pJ := view.axis
  have gap : rack.ε ≤ u.s.fy (u.s.v 241.8)⁻¹ := by
    rw [← view.stage]
    exact view.rack.width.trans (by xpay rack.p.weight_pos [])
  exact {
    book_valid := book
    proper := ⟨_, t.proper⟩
    hatch := view.hatched
    wheel := wheel
    regular := view.rack.spine.mono gap
    flown := view.rack.flown.mono gap
    frame := by rw [← view.stage, ← axis]; rfl
    interior := by rw [← axis]; exact view.rack.spot.interior
    lead := ride.storm.toReady
    lee := ride.lee
    axis := ride.axis
    calm := ride.calm
    ready := ready t res.live
    rear := rear entry (stop doze res)
    close := by
      intro X hx
      have lo : 0 ≤ u.c.ann.level X :=
        (mul_nonneg (by norm_num) (mon_pos _).le).trans hx.1
      exact doze.station t res.price X lo
        (((Price.mon _).of_le lo hx.2).mono (by xpay u.s.weight_pos []))
    fitting := cellar.fitting le_rfl res.fort _ rfl rfl }

/-! ## Local advancement -/

omit [Trainer.Neutral] in
/-- Conditions for opening the loader at entrance. -/
def CanLoad (r : Purse) :=
  ∀ u : Bench r,
    (Ride.pass r).Voucher r.h.ann r.z.dial.a id u.lead u.ledger →
    u.c.LoaderTicket u.s

omit [Trainer.Neutral] in
/-- Supply programs for the awake studio. -/
def CanDeal (r : Purse) :=
  ∀ (u : Bench r) {G en j} {b : Book} {v : Speed b},
    u.c.Ticket u.s G en j → u.c.LoaderTicket u.s →
    b.Valid u.s → v.Valid u.s u.s.lastBand →
    u.c.Dealer u.s v u.allow

variable [ArcTheory] [ElemTheory] [RawTheory] [Logic.Theory] [HullTheory] [Studio.BonusTheory]
  [Trainer.Alliance] [RoomTheory] [RecoveryKit]
  [LoaderTheory] [StationCore] [RescueTheory]
  [Anchor.Oracle] [Anchor.Laws] [Trainer.Traceback] [Trainer.PilotTheory] [GalleryTheory]

theorem advance [Block] {pJ : K} {rule date}
    (h : Slotting r Λ pJ)
    (ready : Anchor.Ready (Ride.param r) (r.y.junction r.h.mz) r.h.ann.toSpine pJ Λ ga)
    (charged : Anchor.Charged r.z.year.junction r.h.ann Λ nextGA)
    (load : CanLoad r) (deal : CanDeal r)
    (weld : Eye.Weld r rule date)
    (ride : Ride.Admission r pJ ga w p) :
    ∃ w' q, Ride.Advance r nextGA w w' q ∧
      r.Dent rule date (Ride.bay r) (4 * Ride.front r) p q := by
  obtain ⟨l, proof⟩ := ride.voucher
  obtain ⟨u, rfl, rfl, rfl, _, _, _, rack, stage⟩ := stand h w l ready charged
  have entry := stage.entry h ride
  have t := stage.ticket h ride
  have loader := load u proof
  -- First solve: through recovery, silently.
  obtain ⟨b, book, wheel, v, speed, g, doze, sleep, cargo⟩ :=
    StationCore.solve t stage.view.legal loader
  -- Awake solve: rescue and recover.
  obtain ⟨w', res⟩ := rescue entry t loader book speed doze sleep cargo
    (deal u t loader book speed)
  have done := stop doze res
  have storm := done.storm entry t
  -- Outgoing load, optical normalization, reconnection.
  have cellar := LoaderTheory.cellar t loader book speed (tier u.s)
  obtain ⟨q, lee, dent, calm⟩ :=
    weld u rack.spine b p w' (requests stage ride entry t book wheel doze res cellar)
  exact ⟨w', q, {
    storm := storm
    same := done.same
    voucher := cellar.exit le_rfl res.fort
    anchor := doze.next t res.price stage.weld
    lee := lee
    calm := calm }, dent⟩

end Bench

/-! ## At an actual year -/

namespace Platform

open Ext.Stage Silo Stage.Scenario
open Calendar (slip)
attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] [Script]

section

variable [Zoom] [Desk] [Desk.Compact] [Scenario]

abbrev today := slip 0
abbrev tomorrow := slip 1
abbrev p := today.year.junction

theorem weight : tomorrow.x = p.weight :=
  (Calendar.f_eq 0).symm

theorem age : tomorrow.age ≠ 0 := by
  have k := Calendar.today.age_next
  change tomorrow.age.val = _ at k
  omega

theorem dial : tomorrow.dial =
    (Dial.fees false today.page today.x p.weight).atPrices :=
  congrArg Dial.atPrices (today.dialPrices_step tomorrow age rfl rfl weight)

/-- Through the whole junction sleeve used by the ticket, we're
within the venue agreement limit. -/
theorem sleeve {x : K} (h : Price (p.fy (0.3 * p.w)) x) :
    |x| ≤ 3 * tomorrow.dial.Ldiam := by
  rw [dial]

  let w := p.fy (db p.m)
  let y := 1e-14 * mon w ^ 2
  change |x| ≤ 3 * y
  have pos : 0 < y := mul_pos (by norm_num) (pow_pos (mon_pos _) _)
  have low : ExactPrice (2 * w) y := by
    simpa only [zero_add, Basin.real_sci, Nat.cast_ofNat] using
      (ExactPrice.real (by norm_num : (1e-14 : ℝ) ≠ 0)).mul ((ExactPrice.mon w).pow 2)
  exact le_trans (Basin.smaller h.abs low.low pos (by unfold w; xpay p.weight_pos [])).le
    (le_mul_of_one_le_left pos.le (by norm_num))

theorem regular [T.Glide.Safe] : ann.Regular p.seam := by
  have reg := T.Glide.Safe.holds.regular 0 Calendar.today
  apply reg.mono
  change T.Glide.fee today.x today.page ≤ today.f * ((today.page.v 241.8 : ℝ)⁻¹)
  xpay today.pos []

theorem placed [T.Glide.Positions] : (spot 0).Placed ann p.m p.weight := by
  rw [← weight]
  exact T.Glide.Positions.holds.placed 0 Calendar.today

end

open D.Clip (purse)

variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista]
  [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
  [Cast] [NomNext]
  [Clip.Valid]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem slot [T.Glide.Safe] [T.Glide.Positions] [WalletTheory] :
    Bench.Slotting purse hall.lam (spot 0).pJ where
  regular := regular
  xlo := placed.x_lo
  xhi := placed.x_hi
  future := weight
  advance := Desk.menu_next 0
  dial := dial
  venue := by
    intro a X hx
    exact congrArg (fun M => Matrix.map M (algebraMap K KC))
      (Clip.Valid.agree true a X (sleeve hx))
  lambda := rfl
  valid := WalletTheory.valid

theorem load : Bench.CanLoad purse := by
  intro u voucher
  exact {
    setup := ⟨tomorrow, age, rfl, rfl, weight, rfl, Clip.Valid.arcade true⟩
    subcue := Set.Subset.refl _
    submove := Clip.move_mono
    rotates := Clip.Valid.rotates true
    rotates' := Clip.Valid.rotates false
    voucher := voucher }

end

open Trainer

public theorem provider
    [Plate.Rules] [Anchor.Oracle] [Lease]
    [T.Glide.Safe] [T.Glide.Positions] [WalletTheory]
    [ArcTheory] [ElemTheory] [RawTheory] [Logic.Theory] [HullTheory] [Studio.BonusTheory]
    [Neutral] [Alliance] [RoomTheory] [RecoveryKit]
    [LoaderTheory] [StationCore] [RescueTheory]
    [Anchor.Laws] [Traceback] [PilotTheory] [GalleryTheory]
    [WardRescue] [EyeTheory] :
    Junction where
  advance h :=
    Bench.advance slot Lease.ready Lease.incoming_charged load
      (fun _ => WardRescue.fund) EyeTheory.weld h

end Platform
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Platform.provider
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
