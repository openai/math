module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Heat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Ephemeris.Shiny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Disarmed
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Outlook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Levy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Bag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Executed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

set_option autoImplicit false

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup _root_.Filter _root_.Topology
open Supply Emission Mountain Latitude Cache Probe Clearance

namespace Hop

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {I : Type} {U : UFrame I} {α : Preamble W}

abbrev Awards (b : Hop α U) :=
  ∀ d, Award (α.rCrew I) U b.pad.data (α.side d).face g.setup.Space

def Purse [MintLaw] (b : Hop α U) (e : Ephemeris α) (x : b.Awards) : Prop :=
  ∀ d A, IsCompact A → ∃ V ∈ 𝓝 1, ∃ r,
    Merchant (α.dial d) (α.rCrew I) U b.pad.data
      (e.rBids d b.x (α.seat b.pad)) (g.setup.outlook A V) r (x d) (x (!d))

def Awards.wage {b : Hop α U} (x : b.Awards) (d : Bool) :
    g.setup.Space → b.object d → ℝ :=
  fun w v => (x d Podium.mainKit w v).re

end Hop

class RevivalLaw : Prop where
  revives {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {I : Type} {U : UFrame I} {α : Preamble W}
    [W.B.Valid] [DG.Db.Law] [MintLaw] [DG.RoofLaw] [PricingAPI]
    {e : Ephemeris α} {L : Daylight g.setup} {d : Iris.Dealer g.setup}
    {b : Hop α U} {x : b.Awards} :
    W.Executed → e.Accepted L → e.Shiny → d.Coverage → e.Warm d →
    b.OK → b.Purse e x → Disarmed b (x.wage false)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
