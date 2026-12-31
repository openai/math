module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutFields

/-!
# Uncut fields at the tuned parameter
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Epoch]

abbrev uframe : ℋ (ℝ → Source.Frame cfg) := uframeOn tuned
abbrev chart : ℋ (X 4 → X 4) := chartOn tuned
abbrev chartInv : ℋ (X 4 → X 4) := chartInvOn tuned
abbrev gHost : ℋ ER.TenF := gHostOn tuned
abbrev gU : ℋ ER.TenF := gUOn tuned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
