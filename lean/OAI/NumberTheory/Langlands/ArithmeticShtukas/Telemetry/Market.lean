module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Heat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Lane.Shipping
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Move
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Outlook

/-!
# Wages back from the rows

Lane pricing through calendar payloads.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

set_option autoImplicit false

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup _root_.Filter _root_.Topology
open Supply Emission Mountain Latitude Cache Probe Clearance

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {α : Preamble W}

variable [MintLaw]

/-- The calendar allows bringing wages back through a lane.

The wage conditions `Merchant` refer not just to raw budgets but to
the era bids; their preservation uses the calibrated
readings at width-qualified recipes. -/
def Ephemeris.Market (e : Ephemeris α) : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J} (L : Lane α U V), L.OK →
  ∀ (r : L.Layout), L.Valid r →
  ∀ (d : Bool) (A B z)
    (x : RowAward (α.rCrew _) (reel U V) L.fast.data (α.pair d).fx g.setup.Space)
    (y : RowAward (α.rCrew _) (reel U V) L.fast.data (α.pair d).fy g.setup.Space),
    (∀ i, Merchant (α.dial d) (α.rCrew J) V (L.tape.strip i).data
        (e.rBids d (L.w i).glow (α.seat (L.tape.strip i)))
        (g.setup.outlook A B) z (x i) (y i)) →
    Merchant (α.dial d) (α.rCrew _) (U.bind fun _ => V) L.pad.data
        (e.rBids d L.x (α.seat L.pad))
        (g.setup.outlook A B) z ((L.voyage r).bill x) ((L.voyage r).bill y)

class MarketLaw : Prop where
  market {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {α : Preamble W}
    [MintLaw] [DG.RoofLaw] [PricingAPI]
    {e : Ephemeris α} {L : Daylight g.setup} {dealer : Iris.Dealer g.setup} :
    e.Accepted L → e.Warm dealer → e.Market

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
