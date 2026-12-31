module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Tripod
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker.Scarlet

public section

noncomputable section

/-! ## Disarmament criterion for a pin lane

Eruption witnessed by the pin trajectory is impossible
at the wages (real and imaginary).
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture Podium _root_.Filter Supply PinBroker

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {I : Type} {U : UFrame I} {α : Preamble W}

abbrev Hop.object (b : Hop α U) (d : Bool) :=
  (((W.Rgov.years I).screen U (α.panel d).F b.pad.data).sec .direct).C.Obj

@[expose] def Disarmed (b : Hop α U)
    {V : Type} (fee : V → b.object false → ℝ) : Prop :=
  ∃ t : Tripod b, ∀ q : b.object false → ℂ,
    (∃ w, ∀ X, fee w X = (q X).re) →
    (∃ w, ∀ X, fee w X = (q X).im) →
    ¬ Erupts t.link α.b.face q

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
