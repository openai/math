module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Circular
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Seats
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate

/-!
# Blueprint law per Era dial

This print run doesn't require existence of a successful booking.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Stereo Cuisine Tide Emission PIT Anchor

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {g : Config F}
variable (W : Hanger g) (L : Daylight g.setup)

structure Catalog : Prop where
  catalog (q : Donor W.T.K) (hq : q.p ∉ g.S₀)
      (d : Oasis.Dial (W.scope q hq) (g.slot (W.scope q hq)))
      (ρ : ℝ) (fc : Col → g.clock.Color) (z : g.setup.Timbre q.p) :
    0 < ρ → d.n.nest.Shines z →
    (circular (W.o q hq) L (W.act q hq).ask d ρ fc z).Good (origin d ρ) (level d)


end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
