module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Job.StageValid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Game

/-!
# Theater hypotheses for exterior expansions

One package used at any stage of either the nonlinear or the response
problem. Keep separate from the histories themselves (see `Optic.Run`
and `Optic.Film`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK

structure Proper (w : Theater) (r : Ask) (d : Hy (Bool → ℝ)) : Prop where
  online : w.Online
  limited : Limited d
  valid (j : Job) : r = .reply j → j.Valid w d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
