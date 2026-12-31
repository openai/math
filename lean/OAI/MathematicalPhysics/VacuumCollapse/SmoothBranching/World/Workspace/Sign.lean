module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Strip

/-!
# Sign decomposition (full visibility)

For the workspace in A, we identify the predictable side and its horizon
by a pointwise sign: the radial graph gap in E, the upper optical strip
label in Upper, with everything earlier on the predictable side.
See Am2.1–2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace

set_option autoImplicit false

@[expose] public section

variable (w : Workspace) (G : Graph.Horizon) (s : Strip w.N)

/-- Candidate predictable side, completed with its portion of Scri. -/
def preA : Set w.N :=
  {x ∈ w.W | (x ∈ w.E → G.gap (w.ec x) < 0) ∧ (x ∈ w.Upper → s.u x < 0)}

/-- Candidate horizon. -/
def hzA : Set w.N :=
  {x ∈ w.E | G.gap (w.ec x) = 0} ∪ {x ∈ w.Upper | s.u x = 0}

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace
