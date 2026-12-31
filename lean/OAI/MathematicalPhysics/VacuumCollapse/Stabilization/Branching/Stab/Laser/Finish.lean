module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Requested
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
import Mathlib.Tactic.ScopedNS
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# Laser admission ticket

We take as input a rendering in pre-laser posture.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

class Requested.API [Stage] [Requested] : Prop where
  iff (e : Cal.Env) : Requested.valid e ↔ ∃ s, Rendered e false s

@[instance_reducible]
def makeRequested [Stage] : Requested where
  valid e := ∃ s, Rendered e false s

theorem makeRequestedAPI [s : Stage] : @Requested.API s makeRequested :=
  by let : Requested := makeRequested; exact ⟨fun _ => Iff.rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.makeRequested Stabilization.Branching.Stab.Laser.makeRequestedAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
