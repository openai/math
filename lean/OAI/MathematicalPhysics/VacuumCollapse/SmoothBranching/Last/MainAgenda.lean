module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Programmed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Premises
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Control

/-!
# Interface to singular seed extraction

For the reflecting application we repeat the assembly of the flat result
in the same calibration and stride context as used for producing the
singular seed. `Endgame.capture` then gives the following agenda.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Last

set_option autoImplicit false

public section

open Filter Launch Interior

class Agenda [Target] [BaseStation] [BiGauge] [BiSeries] [Scene] [LaunchBase]
    [EngineConfig] [Obs.Control] : Prop where
  diaries (c : ℕ → Data) : Premises c → ∀ᶠ n in atTop,
    Diary Target.r EngineConfig.fw EngineConfig.script Obs.Control.dials (c n)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Last
