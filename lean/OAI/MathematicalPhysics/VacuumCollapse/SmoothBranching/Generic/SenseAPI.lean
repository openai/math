module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.GenericDetect

/-!
# Genericity of detection (Cf)

On any post-stable arena chart, selection for sensing only removes a meager
set of tuned plays. This version lets the optics and sensing selections
be combined in one gallery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
@[expose] public section

open Stab

class SensorAPI [Tracks] [Stadium] : Prop where
  residual (u : Arena) : u.Good → ∀ᶠ p in residual Page, u.Has p → (u.star p).Detects

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
