module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Disarmed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Executed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Fee
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Outlook
public import OAI.NumberTheory.Langlands.TelemetryPalette
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Author
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Warrant

public section

noncomputable section

/-!
## Pin arbitration endpoint

If a pair of wages is insured on focused regions, we can choose
a tripod such that no erupting bill can be represented (real and
imaginary parts) by the first wage.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open DG
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture Podium _root_.Filter Supply
open MGL FieldSetup PinBroker

section
variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {I : Type} {U : UFrame I} {α : Preamble W} {b : Hop α U}

structure Insured [Db.Law] [MintLaw] [RoofLaw] [Probe.PricingAPI] (t : Tripod b)
    (v : ∀ d, g.setup.Space →ₗ[ℝ] (b.object d → ℝ)) : Prop where
  paid (d) : Bill.Sound (V := g.setup.Space)
    ((t.o.dock (α.panel d).F (big W.routes)).price (fun _ => Complex.I)) (v d)
  warrant (d : Bool) (G : Sweep.Grid) (A) :
    IsCompact A →
    Till.Warrant t.link (α.panel d) (α.panel (!d)) g.clock.totalDim G
      (Space.climate g.setup) (Offset.Haar g.setup.n F g.setup.b) (Space.focus g.setup A)
      (v d) (v (!d))
      (Author _ t.link (α.panel d) (α.panel (!d)) g.clock.totalDim)

end

class LastLaw : Prop where
  settle {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {I : Type} {U : UFrame I} {α : Preamble W} {b : Hop α U}
    [W.B.Valid] [U.CI] [Db.Law] [MintLaw] [RoofLaw] [Probe.PricingAPI]
    {v : ∀ d, g.setup.Space →ₗ[ℝ] (b.object d → ℝ)} :
    W.Executed → b.OK → (∀ t : Tripod b, Insured t v) → Disarmed b (v false)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
