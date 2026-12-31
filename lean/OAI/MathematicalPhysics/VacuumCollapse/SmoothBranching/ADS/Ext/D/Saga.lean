module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat.OfWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ride
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderFront
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Days
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.PlateWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage

/-!
# Into the stations, and back out

In the compact iteration between one year and the next, we operate a
pair of stations with sharp frequency and width constraints.

This file has through-conditions for that traversal. Of particular
concern are the excursion away from ordinary effective fields into
lower surrogates, earning prices there, and getting back. So we state:

* `Offer`: earnings reaching the L stations, from previous passes
  and axial reduction. Beds of metrics, linked to station winds with
  blank programs. Effective fields are for the incoming year's plans,
  without the faster guest.
* `Consign`: earnings with fresh programming, through to a lower
  depth at which we can exit via a quiet germ.
* `Quiver`: moving from `Offer` to eligibility for the first station.
* `Ferry`: `Consign` with the coat to be stored.

The lower-depth achievements here are not the entire wake extension.
For instance, there is a further edit of optical comparison data to
come. So `Consign` includes a guarantee (`redeem`) about plates
**after** another patch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo Stage.Scenario
attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Relay.Loom] [E.Size] [G.Maker]
variable [Script] [Cast] [NomNext] [LastBed] [LastPlate]

local notation "r" => Clip.purse
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

namespace Saga

abbrev entry [Zoom] (s : Purse) := 1e-14 * s.z.dial.Ldiam

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Both effective equations, on scanner tests requiring
accuracy through the respective ranks. -/
abbrev Upper (a : Prize K KC) (p : Plate K) (x : K4) : Prop :=
  ∀ j : Year.Rank, hall.Scan (z).X (-0.02) x →
    ahead.through ((j.val : ℤ)-1) 0 x ≤ 0.977 →
    a.Fits hall (hall.coneWidth (z).X (-0.02)) (54.8 * (z).year.p j) p x

abbrev offerPrize (b : K → Cloth K) (v : K) :=
  PlainPrize hall.lam ahead.toTicket (ahead.ledger v) 0 (b v)

/-- For one pass label `χ`: wages and equations reached on the way
in. Vacuum is asked across labels; some pledges only apply at zero.
Besides that label there is a slow parameter. -/
structure Bid (w : Wind (r).active) (p : Plate K) (χ : K) (b : K → Cloth K) : Prop where
  gross : Warden.Gross ((z).x * c 75) hall (y).time venue (5 - (y).X⁻¹) b
  cast (v x) : w.g v x = (b v x).map KC.ofK
  nom (v x) : Price ((z).x * (z).page.v 225) (b v x - NomNext.g v x)
  last (x) : χ = 0 → Price ((z).x * (z).page.v 225) (b 0 x - LastBed.g 0 x)
  far (x) : χ = 0 → 2 * (z).dial.Hdiam < hall.level x → b 0 x = LastBed.g 0 x
  vac (v x) : x ∈ (r).door (entry r) → Price ((r).tier 0.68 x) ((offerPrize b v).E x)
  fits : χ = 0 → ∀ x ∈ (r).door (entry r),
    (offerPrize b 0).Fits hall ((r).port 0.68) ((r).tier 0.68 x) p x
  upper : χ = 0 → ∀ x, Fuzzy (0.09 * (z).dial.Ldiam) (hall.level x) →
    Upper (offerPrize b 0) p x

/-- The offer, including an optical plate. -/
structure Offer (w : K → Wind (r).active) (p : Plate K) : Prop where
  bid (χ) : ∃ b, Bid (w χ) p χ b
  blank (χ) : (w χ).f = 0
  keel : (r).Keel 0.68 ((r).width 75) p
  axis : (r).Axis (r).wall p
  paid : Plate.Paid ((z).x * c 180) (p.S - (LastPlate.p 0).S)
  compact : Plate.Confined (y).X p.S
  zone : ∀ t ∈ Plate.slit, Plate.Zone hall (y).X t.1 → p.H t = (LastPlate.p 0).H t
  high : ∀ t ∈ Plate.slit, 85/1000 ≤ hall.R t.1 → p.H t = (LastPlate.p 0).H t
  axial : ∀ t ∈ Plate.slit, hall.R t.1 ≤ Plate.seam (z).X →
    ¬ Plate.Zone hall (y).X t.1 → Plate.AxialAt p.H t
  far : ∀ t ∈ Plate.slit, 2 * (z).dial.Hdiam < hall.level t.1 →
    p.S t = (LastPlate.p 0).S t ∧ p.H t = (LastPlate.p 0).H t

end Saga

/-- Eligibility to enter with surrogate earnings. -/
class Quiver : Prop where
  enter [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {w p} (h : Saga.Offer w p) :
    (∀ χ, (r).Storm (Saga.entry r) 0.65 30 .entered (w χ)) ∧
    (r).Lee (Saga.entry r) 0.65 ((r).width 75) (w 0) p

variable [Plate.Rules] [J.Anchor.Oracle] [J.Trainer.Lease]

namespace Saga
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

abbrev g (w : Wind (r).active) : Cloth K := fun x => (w.g 0 x).map KC.re

abbrev prize (w : Wind (r).active) :=
  PlainPrize hall.lam ahead.toTicket (ahead.ledger 0) (Coat.ofWind w 0) (g w)

local notation "u" => J.Ride.front r

/-- A consignment for the wake extension. -/
structure Consign (w : Wind (r).active) (p : Plate K) : Prop where
  storm : (r).Storm u 0.33 16 .merged w
  voucher : ∃ l, (J.Ride.exit r).Voucher hall.ann (z).dial.a still w l
  anchor (x : K4) : hall.level x ∈ Set.Icc 0 (10 * u) →
    Price ((z).year.f * (z).year.menu.v 233.97)
      (w.g 0 x - (J.Trainer.Lease.incoming x).map (algebraMap K KC))
  cast (x) : w.g 0 x = (g w x).map KC.ofK
  gross : Warden.Gross ((z).x * c 75) hall (z).time venue (5 - (y).X⁻¹) (fun _ => g w)
  price (x) : Price ((z).x * (z).page.v 225) (g w x - NomNext.g 0 x)
  last (x) : Price ((z).x * (z).page.v 225) (g w x - LastBed.g 0 x)
  far (x) : 2 * (z).dial.Hdiam < hall.level x → g w x = LastBed.g 0 x
  upper (x) : u ≤ hall.level x → Upper (prize w) p x
  inlet (x) : hall.level x ∈ Set.Icc u (3*u) →
    (prize w).Fits hall (hall.coneWidth (z).X (-0.02)) (55.1 * (z).year.p 0) p x
  gold (x) : hall.level x ∈ Set.Icc u (3*u) → ¬ (r).inAp x →
    (prize w).Fits hall (hall.coneWidth (z).X (-0.02)) (8.3 * (z).year.P 31) p x
  lee : (r).Lee u 0.33 ((r).width 77) w p
  calm : (r).Calm (4*u) p
  time : Plate.Time (z).time.inherited p.H
  axis : (r).Axis (4*u) p
  axial : ∀ t ∈ Plate.slit, |hall.level t.1| ≤ 4*u → Plate.AxialAt p.H t
  remote : ∀ t ∈ Plate.slit, 2 * (z).dial.Hdiam < hall.level t.1 →
    p.S t = (LastPlate.p 0).S t ∧ p.H t = (LastPlate.p 0).H t
  redeem : ∀ q, Plate.Valid ((r).width 79) q → Plate.Time (z).time.inherited q.H →
    Plate.Spin hall.mz q.H → q.S = p.S → (r).Patch (4*u) p q → (r).Axis (4*u) q →
    Plate.Handover Plate.Rules.island Plate.day1 hall y z (LastPlate.p 0) q

end Saga

/-- After the stations, delivering also the outgoing coat. -/
class Ferry [OutCoat] : Prop where
  ready [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    ∃ w p, Saga.Consign w p ∧ Coat.ofWind w 0 = OutCoat.f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
