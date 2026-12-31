module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyFarStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchModelAF

/-!
# Stronger regularity on model-AF data: far estimate

Enables passage to the workspace conclusion. Here only encoded for Wide
mode since `Middle.FarsOK` already gives the result in Strong mode.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model

set_option autoImplicit false

public section

open Filter

class Chord [Run] [LaunchMode] [Deck] [Fars] : Prop where
  success : LaunchMode.strong = false →
    ∀ᶠ n in atTop, (Run.d n).ModelAF →
      Far.StrongEst (Fars.h n) Deck.ref.low

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model
