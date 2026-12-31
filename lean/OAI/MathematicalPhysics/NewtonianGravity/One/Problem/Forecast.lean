module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.MatchSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.FarRule

/-!
# Forecasting the train (Paper I, matching and prediction)

We make the designated choices for all runs, all program operands. Use
the installation (Input T), then choose a matching atlas for encounters,
then a predictor to supply the atlas' parameters (pose, propagated half
states) and actual encounter settings.

* Poses: determined common to past and future, and allow constructing
  actual layouts.
* Half states: data propagated from the far end, e.g. the pole for the
  inbound control. Need high power accuracy but do not need exact infinite
  solutions. Tips are the exact pairings on each edge, from the forecast
  half states.
* Encounter settings: headers, mass initializers and yaw commands. The
  placements they induce enter these very pairings.

This file records the choices. Specific projections are made in lightweight
interfaces, so that the whole forecast doesn't need to be visible in most of
the subsequent development.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem

open Three (Knobs)

variable (P : Problem) (k : Knobs)

def rig := P.matchRig k (P.farRule k)
def atlas := P.atlasFor k (P.farRule k)
def model := (P.atlas k).model (P.rig k)

irreducible_def predictor : Predict.Predictor P.D P.r :=
  select fun p => p.Valid (P.model k) P.m (P.theme k) (P.atlas k).J k

namespace Run
variable {P} (x : P.Run)

def forecast := P.predictor x.k x.song x.prog

def wide := x.forecast.wide (P.model x.k) x.song

def tips (ζ : ℝ) :=
  (P.atlas x.k).tips (P.rig x.k) x.song (x.wide ζ) x.forecast.pose (x.forecast.far ζ)

end Run
end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
