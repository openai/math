module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Still

/-!
# After the passes

In addition to the bed and plate being in good order:

* High accuracy against next year's cutoffs, now without this
  year's cutoffs.
* In the reserved region: preservation of the bed, of inactivity
  of the plate's coordinate change, and of specially high accuracy
  (in case of such inactivity on a disc).

Until the next transition we're still using this year's guest;
see `lastPrize`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [RSky.Lamp]
variable [Script] [Cast]

attribute [local instance] Scenario.calendar

local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1
local notation "u" => hall.coneWidth (Almanac.X (Slip.toAlmanac y))

open Filter

/-- Products after peeling. -/
class Serve [NomNow] [NomNext] [MixBed] [PassPlate] [TrayCoat] [Passport.Still]
    [LastBed] [LastPlate] : Prop where
  gross [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Warden.Gross ((y).x * c 160) hall (y).time venue (5 - (y).X⁻¹) LastBed.g
  healthy [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    Healthy (LastBed.g v x)
  peeled [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Plate.Peeled hall y PassPlate.p LastPlate.p
  price [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    Price ((y).year.cheap 0 / 2) (LastBed.g v x - MixBed.g v x)
  paid [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v) :
    Plate.Paid ((y).year.cheap 0 / 2) ((LastPlate.p v).S - (PassPlate.p v).S)
  earn [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v) (k : Year.Rank) (x) :
    hall.Scan (y).X 0.95 x → ahead.through ((k.val : ℤ) - 1) v x ≤ 0.982 →
    (lastPrize v).Fits hall (u 0.95) ((z).year.output k) (LastPlate.p v) x
  stays [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    x ∈ Passport.Still.calm v → LastBed.g v x = MixBed.g v x
  quiet [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    x ∈ Passport.Still.calm v →
    (∀ᶠ x' in nhdsZ x, ∀ ξ, ξ ≠ 0 → (PassPlate.p v).S (x', ξ) = 0) →
    ∀ ξ, ξ ≠ 0 → (LastPlate.p v).S (x, ξ) = 0
  reserve [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    x ∈ Passport.Still.calm v →
    (∀ x' ∈ disc ((z).x * c 191) x, ∀ ξ, ξ ≠ 0 → (PassPlate.p v).S (x', ξ) = 0) →
    hall.Scan (y).X 0.95 x →
    ∀ p ≤ (z).year.cap / 2,
      (mixPrize v).Fits hall (u 0.03) p (PassPlate.p v) x →
      (lastPrize v).Fits hall (u 0.95) p (LastPlate.p v) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl
