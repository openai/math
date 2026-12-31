module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Fragment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasSignal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online

/-!
# Piercing playback

To construct an exchange between the interior and exterior solvers
we will use the chamber playback. This interface supplies the singular
piercing solutions that let the playback isolate an exterior regular
forcing problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload

set_option autoImplicit false

open scoped VacuumCollapse.Extensions.Matrix

open Ultra
open scoped FastInstances ContDiff
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

public class Pierce : Prop where
  armed (w : Theater) (d : Hy (Bool → ℝ)) (side : Bool) :
    w.Online → Ev (ContDiff ℝ ∞ (w.site.form d side).P) →
    Arsenal w.scale (w.site.form d side)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload
