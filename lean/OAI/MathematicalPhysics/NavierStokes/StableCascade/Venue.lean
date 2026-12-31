module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Pins
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Glass
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Needle
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Flare
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Premiere

/-!
# Deploying in Main; the through replay as input

This seam is where the booth budget for the Ascent cache
meets the stock winding replay. Compare also Tail.Real.

* `Venue`: the booth.
* `Ap`: deployment (optics for preparation, and extraction
  to read out a program paid for at this booth).
* `Screening`: the needle (the real replay).
* `Admitted`: its conditions, including compatibility with the
  common deployment budget.
* `Premiere.OK`: prepared program, using that needle.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.LayerGeneration

open Analysis.AsymptoticField LocalizedVorticity LocalizedVorticity.Lens

class Venue where
  booth : RepresentativeSequence Booth

variable [LayerGeneration.Cache] [Venue]

def Venue.pay : RepresentativeSequence ControlBudget :=
  fun i => (Venue.booth i).budget ((LayerGeneration.Cache.p i).tierBudget 60000)

class Venue.Ap [p : Params] [Scale] : Prop where
  aperture : Ev i, LayerGeneration.Aperture (LayerGeneration.Cache.p i) (Venue.booth i)
  optical : Ev i, LayerGeneration.Purify.Optical (LayerGeneration.Cache.p i) (Venue.booth i)
  length : Ev i, (Venue.booth i).L = scalePower (p.S 218) i
  rapid : Rapid (fun i => (Venue.booth i).ε)
  flare : Main.MainFlare Venue.pay

end StableCascade.LayerGeneration

namespace StableCascade.LaunchDepth
open Analysis.AsymptoticField LayerGeneration

class Screening where
  n : RepresentativeSequence LayerGeneration.Needle

class Screening.Admitted [Screening] [LayerGeneration.Cache] [Venue] : Prop where
  p (i) : (Screening.n i).p = Cache.p i
  booth (i) : (Screening.n i).booth = Venue.booth i
  ok : Ev i, (Screening.n i).OK

end StableCascade.LaunchDepth

namespace StableCascade.LayerGeneration
open Analysis.AsymptoticField LaunchDepth

class Premiere.OK [LayerGeneration.Premiere] [Screening] [LayerGeneration.Cache] : Prop where
  ready : Ev i, (LayerGeneration.Premiere.program i).Ready (LayerGeneration.Cache.p i) 500
  relates : Ev i, (Screening.n i).Relates (LayerGeneration.Premiere.intro i)
    (LayerGeneration.Premiere.program i)

end StableCascade.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
