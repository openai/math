module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs

/-!
# Damping transfer between chambers

Reverse time and reparametrize space on the disk core (where the true D time
coordinate agrees with minus the time coordinate in the mirrored chamber).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye

set_option autoImplicit false

public section

open Cyl Damping

class ReverseAPI : Prop where
  freqD {g : Fabric} {ν : ℝ} (h : ∀ b, Base (face b g))
    (hc : ∀ x ∈ X, ContDiffAt ℝ 2 g x)
    (hi : Freq ν (gi (face true g)) coreI) : Freq ν (gd g) coreD

  calmD {g : Fabric} {ν : ℝ} (h : ∀ b, Base (face b g))
    (hc : ∀ x ∈ X, ContDiffAt ℝ 2 g x)
    (hi : Calm ν (gi (face true g)) coreI) : Calm ν (gd g) coreD

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye
