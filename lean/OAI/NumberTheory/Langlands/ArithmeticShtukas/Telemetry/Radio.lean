module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Ephemeris
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Radio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Basic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Carrier

/-!
# Tuning in

An Ephemeris carries planned payloads at the seats and in the hall.
Here we read their poses by radio.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Anchor Emission UV Cuisine Tide PIT Telemetry

set_option backward.isDefEq.lazyProjDelta false

variable {α : Preamble W}

/-- Left side at aperture 1, sensors indexed by pose. Such a dish sees
the bare venue; further selection and assembly happen in Lite. -/
abbrev dish {L : Ac.{0}} [Tensor L] {S : Theme I}
    (y : Years L S) (m : S.Records) (k : Payload α U (y.lamp m)) :
    Lite.Dish α.Pose y U .direct α.b.face m :=
  let sensors (i : α.Pose) := Bear.radio y U .direct α.b.face m
    (α.strait false 1).left.Wide (k.x i) (Arch.vertex y U α.b.face m)
  ⟨fun i => (sensors i).target, fun i => (sensors i).arrow⟩

def Ephemeris.radio (e : Ephemeris α) :
    Lite.Radio W.street .direct α.s α.q α.b α.Pose where
  here := dish (α.G.years _) α.hall.data (e.hall false 1)
  listen x i := dish (W.Rgov.years _) i.data (e.pilot x i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
