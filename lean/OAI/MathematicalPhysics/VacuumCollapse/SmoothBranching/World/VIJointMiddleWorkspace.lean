module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CreaseFilm
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission.Mission
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.MiddleMode

/-!
Canonical mission during the visible seed construction:
the MG development in a creased SB workspace.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false
@[expose] public section
noncomputable section

open BlackHoleFormation.Joint

abbrev Workspace.mission (w : Workspace) : Mission where
  M := w.N
  g := w.g
  U := w.preC ∩ w.P
  σ := w.σ

variable {w : Workspace} {d : Data} {gi ge : V 4 → Mat 4 4}
    {F : Sky w.N} {p : Emitter.Profile}

theorem Film.valid (h : Film w d gi ge F p) : w.mission.Valid :=
  h.complete.mg

theorem Film.data (h : Film w d gi ge F p) : w.mission.data = d :=
  h.complete.ready.data

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
