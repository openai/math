module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Game
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonClock
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Blend

/-!
# Report guarantees across the chamber movements

* Clipping: on each Main memory movement, model report vanishes
  off its right-open interval. Even after taking a tangent.
  Also stated on the Minus forge.
* For Main continuation after writing (`Activation.Pace`):
  clipping and regularity, also prefix causality — we're going
  to feed back through a cavity interval.
* `RegularStages.BlendLaw`: full Main report with all-order spatial fees.
  Including tangent.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Analysis.AsymptoticField RegularStages

/-! ## Timing -/

namespace Aura

open CapsuleExposure Activation WakeConstruction

variable [Scale] [Params]

structure Timed (a b : Hyper ℝ) (y : Dot Fax.X) : Prop where
  val {t} : t ∉ Set.Ico a b → SmTime.trace y.val t = 0
  vel {t} : t ∉ Set.Ico a b → SmTime.trace y.vel t = 0

variable [Width]

class Clipped [Gates] : Prop where
  main {x y} : (Gates.enter .early).At x y → Timed 0.130 0.147 y
  minusFlash {s x y} : (Gates.flash .late s).At x y → Timed 0.030 0.042 y
  mainFlash {s x y} : (Gates.flash .early s).At x y → Timed 0.147 0.153 y

class Coda [Screens] [Palette] : Prop where
  writer {x y} : Palette.run.At x y → Timed 0.153 0.18 y.l

end Aura

/-! ## Activation -/

namespace Activation

variable [Scale] [Params] [Screens] [Engine]

class Pace : Prop where
  reg : Engine.run.Reg (Budget.fee 929.3)
  fee {x} : Engine.run.Ok x → ‖Engine.run.out x‖ ≤ Budget.fee 929.3
  timed {x y} : Engine.run.At x y → Aura.Timed 0.18 Age.last y
  causal_val {x x' t} :
    Engine.run.Ok x → Engine.run.Ok x' →
    x.1 = x'.1 → AmbientField.Through t x.2 x'.2 →
    Set.EqOn (SmTime.trace (Engine.run.out x)) (SmTime.trace (Engine.run.out x')) (Set.Ico 0 t)
  causal_vel {x y x' y' t} :
    Engine.run.At x y → Engine.run.At x' y' →
    x.l = x'.l → AmbientField.Through t x.r.val x'.r.val → AmbientField.Through t x.r.vel x'.r.vel →
    Set.EqOn (SmTime.trace y.vel) (SmTime.trace y'.vel) (Set.Ico 0 t)

end Activation

/-! ## Film -/

namespace RegularStages

open CapsuleExposure AmbientField

variable [Scale] [Params] [Width] [Activation.Screens]
  [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps]
    [CascadeTransport.Express] [CascadeTransport.Fleet]
  [Gates] [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op]

class BlendLaw : Prop where
  main {m f} : Valid m f → Blend f.main.val ∧ Blend f.main.vel

end RegularStages
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
