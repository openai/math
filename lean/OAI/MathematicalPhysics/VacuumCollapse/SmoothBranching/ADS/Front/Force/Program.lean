module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaFlame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootChange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APITail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIFields

/-!
# Incoming drives

Following ADS (`ysetup`, force), split the incoming wave source for
the soft argument and for launching the leading wave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Micro

open Action Soft
open scoped FastInstances FastInstances.Normed

/-- Soft part (actual scale) and drives for the medium and hard waves
(normalized, `false` for medium). -/
class Program [Dial] [Fleet] where
  softAt [Voyage] [UIdx] : Control → Wave
  driveAt [Voyage] [UIdx] : Control → Bool → ℝ → SField WaveIx

export Program (driveAt softAt)

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet] [RawKit] [Stage] [Strip.Seed]
  [Kit] [Aux] [Program]

def drive [Voyage] [UIdx] [Aim] := driveAt control

def kindling [Voyage] [UIdx] [Aim] := softAt control

structure Pieces [Voyage] [Shot] : Prop where
  low_score : Score 0.02 kindling
  low_near : Near kindling 0
  low_freq : Ev (∀ i, N ^ (zed / 40) ≤ lam i.1 → kindling i = 0)
  low_cost : OBall mist 1 kindling m
  low_odd : ∃ q : ℝ, 0 < q ∧
    OBall puff 1 (oddPart (kindling - aux (Launch.amp control))) (m + M ^ q * ‖Launch.amp control‖)
  stops : Ev (∀ b t, t ∉ Set.Icc (Strip.time (-11)) (Strip.time 0.5) → drive b t = 0)
  split : Moot (injectU† incoming - kindling -
    m • (Lamp.loop (drive false) + Lamp.loop (drive true)))
  ell_high : OBall faint 1 (hicut (N ^ (zed / 40)) (ellLift† incoming)) (m * N ^ (-10 * eps))

class Ready : Prop where
  cont [Voyage] : Ev (∀ b i, ContinuousOn (fun p : Control × ℝ => driveAt p.1 b p.2 i)
    (controlSet ×ˢ Set.univ))
  zero [Voyage] : Ev (∀ w ∈ controlSet, w.1 ≤ 1 / 2 → driveAt w = 0)

class ProgramOK [WGeo.Yard] [Cups] : Prop where
  pieces [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] : Pieces
  fuel [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] : ∀ b, Fuel b (drive b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force
