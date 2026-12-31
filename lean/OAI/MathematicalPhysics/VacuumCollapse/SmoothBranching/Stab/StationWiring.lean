module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationFlow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR.API

/-!
# Attaching the meters

Conditions to be ready and to have the convergence hypotheses needed
for meter estimates.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

noncomputable section

open Ultra Set

namespace Console

variable {θ : Turf} (s : Console θ)

structure Wired (U W : Set (V 4)) : Prop where
  works : s.cmd.kit.Works s.cmd.job 6
  reads : MR.Reads U W s.toRun s.cmd
  west : ∀ x ∈ interior U, sp x ∈ Ha.ki
  east : ∀ x ∈ interior W, sp x ∈ Ha.ke s.cap
  period : s.cmd.job.P = s.P
  depth : MR.depth s.cmd + 2 ≤ θ.pitch

end Console

class WiringAPI [Cusp.Engine] : Prop where
  arms {θ : Turf} {s : Console θ} {U W} :
    s.Wired U W → s.On → s.Union ⊤ θ.pitch → MR.Arms U W s.toRun s.cmd
  following {θ : Turf} {s : Console θ} {t : Hy (Console θ)} :
    s.Close t → s.On → s.Union ⊤ θ.pitch → s.cmd.job.P = s.P → MR.depth s.cmd + 2 ≤ θ.pitch →
    Ev t.OnAir → MR.Following s.toRun s.cmd t.toRun t.cmd

namespace Console.Wired
export WiringAPI (arms)
end Console.Wired

namespace Console.Close
export WiringAPI (following)
end Console.Close

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
