module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumTuned
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual

/-!
# The drum from the annual schedule

The actual equation uses exactly one fixed scene. In particular we
hard-code one calibration (per long cycle), instead of trying to
recalibrate in any of our trials for replay. The scheduled ticket
of the cycle determines that calibration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stab Ha Ultra Param Code

section
variable [Cal.Device] [Cal.Program] [Bench] [Scope] [Stock] [Annual]

def drumRoll : Hy Roll := rollT working

/-- Long-cycle schedule of biases, as in Ca2. -/
def drumBias : Hy (ℤ → ℝ) :=
  fun i ↦ biasT (ticket (cal.label i)) i

def drumScene : Hy Scene :=
  drumRoll.scene (Scope.scene working).setup drumBias

end

/-- Drum uses the actual equation. -/
class DrumActual [Cal.Device] [Cal.Program] [Bench] [Scope] [Stock] [Annual] [Drum] : Prop where
  env_scene : Ev (∀ f, env f = (drumScene.env (Ground.curry f)).uncurry)
  accel_scene : Ev (∀ f, accel f = (drumScene.F (Ground.curry f)).uncurry)
  lin_scene : Ev (∀ f, lin f = (drumScene.lc (Ground.curry f)).uncurry)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
