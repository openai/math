module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Glaze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerQuery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.PlateWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.ORoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Accuracy at milestones in a step

Basic claims about effective fields in full-year regimes of
the compact iteration. Compare ADS breact. Prices for both the
density and optical error at milestones, and presentation by real
fields when entering or leaving a year (checking against the stored
state).

For additional claims through the correction passes see `Serve`.
Note these calls include an imprint (the guest), as well as actual
current-year programs (coat) when applicable.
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

/-! ## All prices in zoom scalars -/

section

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Side of the main lane away from the low annular boundary. -/
def Far (a : Hall K) (x : Fin 4 → K) : Prop :=
  a.lane = .main ∧ a.d ^ s 630 ≤ a.level x

section
variable [NomNow] [TrayBed] [TrayCoat]

/-- Incoming (one year). -/
abbrev inBundle : Bundle :=
  ⟨.one current.toTicket, current.ledger, current.ledger, hall.lam, TrayCoat.f, TrayBed.g⟩

def inPrize (v : K) : Prize K KC := inBundle.prize v

/-- Accuracy on entrance. -/
def EntryHere [TrayPlate] : Prop :=
  ∀ v, Entry y hall (fun j => current.through j v) (inPrize v) (TrayPlate.p v)
end

section
variable [NomNext] [OutBed] [OutCoat]

/-- Outgoing (one year). -/
abbrev outBundle : Bundle :=
  ⟨.one ahead.toTicket, fun _ => ahead.ledger 0, fun _ => ahead.ledger 0,
   hall.lam, fun _ => OutCoat.f, fun _ => OutBed.g⟩

def outPrize : Prize K KC := outBundle.prize 0

/-- Requested accuracy on leaving. -/
def TuckHere [OutPlate] : Prop :=
  Tuck z hall (fun j => ahead.through j 0) outPrize OutPlate.p
end

variable [NomNow] [NomNext]

section
variable [MixBed] [TrayCoat]

/-- In the overlap: both this year's portfolio and next year's
advance portfolio. -/
abbrev mixBundle : Bundle :=
  ⟨.two current.toTicket ahead.toTicket, current.ledger, ahead.ledger,
   hall.lam, TrayCoat.f, MixBed.g⟩

def mixPrize (v : K) : Prize K KC := mixBundle.prize v

/-- Requesting high accuracy on one side of the arena (to be
supplied by the corresponding renewal operation). The `true`
case is towards the low annular boundary in the main lane and
everywhere in the other lanes. -/
def MixWaiver [MixPlate] (localPatch : Bool) : Prop :=
  ∀ (v) (k : Year.Rank) x, hall.Scan (y).X 0.02 x →
    current.through 31 v x ≤ 0.96 →
    ahead.through ((k.val : ℤ) - 1) v x ≤ 0.99 →
    (if localPatch then ¬ Far hall x else Far hall x) →
    (mixPrize v).Fits hall (u 0.02) ((z).year.stop k) (MixPlate.p v) x
end

variable [LastBed]

/-- After the passes: the advance portfolio, but still with
*this* year's guest. -/
abbrev lastBundle : Bundle :=
  ⟨.half current.toTicket ahead.toTicket, current.ledger, ahead.ledger,
   hall.lam, fun _ => 0, LastBed.g⟩

def lastPrize (v : K) : Prize K KC := lastBundle.prize v

end

/-! ## Contracts -/

/-- Decoding the effective fields at a subsequent year. -/
class Cup [NomNow] [TrayBed] [TrayCoat] [Glaze] : Prop where
  link [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (old : (y).age ≠ 0) (v : K) :
    (inPrize v).Link (Glaze.read point Hand.old)
  period_time [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v t : K)
      (hr : Round (y).time.inherited (y).time.slow 0 t) :
    (∀ x, (inPrize v).E (x + Pi.single 0 t) = (inPrize v).E x) ∧
    (∀ r ∈ Plate.band, (inPrize v).graph (Plate.shift t r) = (inPrize v).graph r)

/-- Outgoing presentation. -/
class Wash [NomNext] [OutBed] [OutCoat] [Glaze] [Written] : Prop where
  link [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    outPrize.Link (Glaze.read point.next Written.new)

/-- Entrance claims: effective accuracy and also accuracy for
bare fields on the full testing region. -/
class Receipt [NomNow] [TrayBed] [TrayPlate] [TrayCoat] : Prop where
  entry [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : EntryHere
  bare_density [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v : K) (x : Fin 4 → K) :
    hall.Scan (y).X 0.005 x →
    Price ((y).f * (y).page.v 213)
      (EE.Spot.density hall.lam (EE.Spot.vol (TrayBed.g v)) (TrayBed.g v) x)
  bare_graph [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v : K) (x : Fin 4 → K) :
    hall.Scan (y).X 0.005 x →
    ∀ ξ, ξ ⬝ᵥ ξ = 1 → hall.Cone (u 0.005) x ξ →
    Price ((y).f * (y).page.v 213)
      ((TrayPlate.p v).target (x, ξ) - OpticK.root (TrayBed.g v x) ξ)

/-- Accuracy in the overlap: current prices very broadly,
tomorrow's prices on a part spared by the passes. -/
class Walnut [NomNow] [NomNext] [MixBed] [MixPlate] [TrayCoat] : Prop where
  today [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v : K) (j : Year.Rank) (x) :
    hall.Scan (y).X 0.02 x →
    current.through ((j.val : ℤ) - 1) v x ≤ 0.96 →
    (mixPrize v).Fits hall (u 0.02) (54.1 * (y).year.p j) (MixPlate.p v) x
  tomorrow [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v : K) (k : Year.Rank) (x) :
    hall.Scan (y).X 0.02 x →
    current.through 31 v x ≤ 0.96 →
    ahead.through ((k.val : ℤ) - 1) v x ≤ 0.99 →
    (mixPrize v).Fits hall (u 0.02) ((z).year.stop k) (MixPlate.p v) x

/-! ## Offers (usable even before accuracy) -/

variable [Foyer.Seal]

class InTab [NomNow] [TrayBed] [TrayCoat] : Prop where
  ready [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : inBundle.Ready false
  offer [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    inBundle.Quote id (y).time (z).year

class MixTab [NomNow] [NomNext] [MixBed] [TrayCoat] : Prop where
  ready [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : mixBundle.Ready false
  offer [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    mixBundle.Quote id (y).time (z).year

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl
