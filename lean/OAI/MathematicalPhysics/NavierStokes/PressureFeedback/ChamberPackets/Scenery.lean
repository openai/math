module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Clock
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Reel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Data
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Toll.Read

/-!
# Inventory and scenery

Wiring data for nominal geometry: in Col (`Inventory`) and across raw scales (`Scenery`).
We also inventory a focus time for pricing in raw.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets

open Analysis.AsymptoticField Set Filter

/-- Components of the geometry through the last relabeling;
the final viscous solver is on the raw release of this inventory. -/
class Inventory [Scale] where
  s : VR.Screen
  I : Set 𝓡
  Ω : Set AsymptoticVector3
  R : 𝓡 → ℝ
  y : VR.Footage
  l : VR.Stage

class Inventory.OK [Params] [Scale] [ReelClock] [Inventory] : Prop where
  ready : VR.Ready s I Ω R y l
  inside : ReelClock.span ⊆ I

/-- Time on the axial line used for high-mode discounts. -/
class Telephoto [Scale] where
  focus : 𝓡 → 𝓡

class Telephoto.OK [Scale] [p : Params] [Telephoto] [Inventory] : Prop where
  reg : Regular focus
  bound (z) : ‖dirDerivWithin univ 1 focus z‖ ≤ Real.exp (p.B 811.9)
  localize {x} : Inventory.s.A x ≤ 0.4 → ∀ z,
    ‖z - x 2‖ ≤ Real.exp (-p.B 811.9) → focus z = focus (x 2)

/-- Operative geometry for the nominal rough solve. -/
class Scenery [Params] [Scale] where
  c (i) : Camera (bills i)
  f : RepresentativeSequence Staff

namespace Scenery

class Timed [Params] [Scale] [ReelClock] [Scenery] : Prop where
  a (i) : (f i).a = ReelClock.a i
  b (i) : (f i).b = ReelClock.b i

variable [Params] [Scale] [Scenery]

/-- Before upgrade. -/
class Seated : Prop where
  primed : Ev i, (f i).Primed (c i)

/-- Weights track Col focus. -/
class Focusing [Telephoto] : Prop where
  reads : Toll.Reads Telephoto.focus (fun i => (c i).w)
    (fun i => (f i).a) (fun i => (f i).b)

end Scenery

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
