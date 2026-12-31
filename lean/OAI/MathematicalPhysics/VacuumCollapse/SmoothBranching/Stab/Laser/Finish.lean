module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Requested
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamDefs
import Mathlib.Tactic.ScopedNS

/-!
# Stabilization: top-level interface

We take as input a rendering in pre-laser posture. After running the campaign
we obtain a rendering in post-laser posture, with *full stability* (see Ho).

See in particular Xo and Ah variants of Ho.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option autoImplicit false

@[expose] public section
noncomputable section

class Requested.API [Stage] [Requested] : Prop where
  iff (e : Cal.Env) : Requested.valid e ↔ ∃ s, Rendered e false s

class Finish [Tracks] [Stage] [Requested] : Prop where
  stable {e : Cal.Env} : Requested.valid e → ∃ s, Rendered e true s ∧ s.Stable

@[instance_reducible]
def makeRequested [Stage] : Requested where
  valid e := ∃ s, Rendered e false s

theorem makeRequestedAPI [s : Stage] : @Requested.API s makeRequested :=
  by let : Requested := makeRequested; exact ⟨fun _ => Iff.rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Stab.Laser.makeRequested SmoothBranching.Stab.Laser.makeRequestedAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser
