module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Exchange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Visit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Proper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlStageFlame

/-!
# Mediation interface

In the two-sided game building a linear solution with phase pinning:
the exterior exchange is compatible with receipts of the interior
through-focus players. The mediation depends on macroscopic feedback
solvability at the given pin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload

set_option autoImplicit false

open Ultra Games Optic
open scoped FastInstances

public class Ports : Prop where
  post (w : Theater) (j : Job) (d : Hy (Bool → ℝ)) (q : Hy ℂ) :
    Proper w (.reply j) d → ‖q‖ ≲[w.scale.sub] 1 →
      Tape w (.reply j) (w.site.post j.side j.z j.band q)
  mediates (w : Theater) (j : Job) (d : Hy (Bool → ℝ)) (special : Prop) :
    Proper w (.reply j) d → j.pin →
      Mediates (venue w (.reply j)) special
        (fun k =>
          receipt (w.venue.harbor k.idx)
            (w.site.lamp k.idx).δ (w.site.lamp k.idx).width
            (Flint.device (w.site.lamp k.idx).width) ((w.site.lamp k.idx).strength d))
        (exchange w j special)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload
