module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Slate
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Light
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Aura
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Shelf
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Signal
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Passport


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ExchangeMoments

open Analysis.AsymptoticField
open scoped FastCol

variable [Scale]

section
open Activation CapsuleExposure
open ReturnCalibration

variable [Params] [Width] [Gates]

/-- Stocking through the flash (on Minus campaigns, even through exit). -/
class Lined : Prop where
  minus {a b c} : Aura.Triple 0 a b c → ((0, a, b, c) : PVM.X) ∈ Shelf.minus
  main {a b} : Aura.Pair .early sunrise a b → ((sunrise, a, b) : PVP.X) ∈ Shelf.main

variable [HarmonicTransfer.Return.Baseline] [Tests.Cuts]
variable [Screens] [Engine] [WakeConstruction.Palette]
variable [Repinning.Base] [Coupon] [AmbientField.StageMaps]

/-- Exact, wide rates through the aperture window (on Main campaigns,
through the transition to later estimates). -/
class Serene : Prop where
  minus {a b c} : Aura.Triple 0 a b c → ∀ m, Dawn m (a + b + c)
  main {x a b c M} : Stamp x → Aura.Trio sunrise a b c M → Engine.run.Ok (M, env x) →
    ∀ m ≤ Tests.tb.col, Dawn m (a + b + c + Engine.run.out (M, env x))

end

open Tests BeaconRegistration Cage ReturnCalibration Activation

variable [Params] [Cuts] [Basin] [Width] [Coupon] [Coins]
variable [Repinning.Base] [Screens] [Script] [AmbientField.StageMaps] [Engine]

/-- Late comparison invoice, for constructing outer signal estimates. -/
class Near : Prop where
  near {x M} : Ready x → Awake x.2 M →
    ∀ (t : Hyper ℝ), t.Moderate → t.col ∈ veil → ∀ y, ‖y‖ = ‖innerRing‖ →
      ‖Basin.wind t.col y - screen (Engine.run.out (M, env x.1)) t y‖ ≤ tintErr

end StableCascade.ExchangeMoments

end

end OAI.MathematicalPhysics.NavierStokes
