module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Venue
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Ward
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Grid

/-! # Synchronization of the real and scale-limit replays

The Ascent needle uses two bodies, already in Layer's flat labels.
The smaller body, at the split, uses native depth squared
`Roster.cast.degree * kappa`: this is exactly the longitude degree of the
placement through the split, so the straight longitude in the first winding
matches the flat longitude. From this body to the root of track 2 there are
`Act.extra'` steps.

`stack` matches the motions after accounting for this depth. Also,
match deployed velocity on units, and the trajectory's depth costs.
See `screen` in ScreeningStep.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth
open Analysis.AsymptoticField

open LayerGeneration Cadence BufferedCylinder Asymptotic.Wind
open scoped FastCol FastVector Asymptotic.Hyper

namespace Screening

def InFrame [LaunchDepth.Screening] (u : RepresentativeSequence ℝ) : Prop :=
  Ev i, u i ∈ Set.Icc (LaunchDepth.Screening.n i).s (LaunchDepth.Screening.n i).f

variable [Scale] [Params] [Day] [Hall] [Encore] [Act] [LaunchDepth.Screening]

class Dubbing [Roster] [Cabinet] : Prop where
  s : Represents (fun i => (LaunchDepth.Screening.n i).s) t2.launch
  f : Represents (fun i => (LaunchDepth.Screening.n i).f) (t2.gate nodeF)
  velocity {u t y x} : InFrame u → Represents u t → VRep y x → ‖x‖ ≤ 1 →
    VRep (fun i => (LaunchDepth.Screening.n i).M.velocity (u i) (y i)) (VJet.ceval (t2.whole.cmd t) x)
  ward (i) : (LaunchDepth.Screening.n i).w = Cabinet.kit.W i
  d0 : Represents (fun i => (LaunchDepth.Screening.n i).d0) afterSplit
  R0 : Represents (fun i => (LaunchDepth.Screening.n i).R0) (csqrt (Roster.cast.degree * kappa))
  stack {u t y x} : InFrame u → Represents u t → VRep y x →
    VRep (fun i => (LaunchDepth.Screening.n i).M (u i)
      ((LaunchDepth.Screening.n i).stack (LaunchDepth.Screening.n i).is 1 (y i)))
      (t2.whole.f t (t2.D.anchor afterSplit 0 (zeros Act.extra') x))
  clock {u} {t r : 𝓡} : InFrame u → Represents u t → Represents
    (fun i => (LaunchDepth.Screening.n i).R (u i)) r →
    ‖r‖ ≤ R₂ (LaunchDepth.Track.site t2 0 t) * Act.loom.turns ∧
      R₂ (LaunchDepth.Track.site t2 0 t) ≤ ‖r‖ * Act.loom.turns

end Screening
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
