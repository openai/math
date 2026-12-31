module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereListen
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Result
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Plus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchTarget

/-!
# The single-turn game

Carrier for a successful target and an index-selection challenge, through calibration and on to launch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false

public section

open SmoothBranching

open Filter SmoothBranching.Geometry SmoothBranching.World

class Candidate where
  Q : Stat.Target
  challenge : Challenge

/-- During calibration ensure the high order covers required reserves. -/
@[expose] def Candidate.task [Target] [Candidate] : Challenge where
  chases L j := challenge.chases L j ∧ Merger.reserve Target.r ≤ j
  often := challenge.often.mono fun _ h => h.and_eventually (eventually_ge_atTop _)

class CandidateOK [Candidate] : Prop where
  wins : ∃ Ω, Candidate.Q.GivesLaw Ω ∧ Candidate.Q.Geometry Ω

class PlaysEtude [Candidate] [BaseStation] [Plus] : Prop where
  etude : ∃ z : Tune, ∃ d b T, Candidate.challenge.chases z.L z.j ∧ z.j = Plus.j ∧
    (∃ n : ℕ, 0 < n ∧ BaseStation.P = n * T) ∧
    Listen Candidate.Q z d b T BaseStation.e (edge BaseStation.e rim stop)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
