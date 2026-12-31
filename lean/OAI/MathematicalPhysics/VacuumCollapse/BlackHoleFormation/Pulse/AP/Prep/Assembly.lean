module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSolveAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Results

/-! Providers for AP preparation and Goursat evolution. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

public section
noncomputable section

section
namespace Pulse.AP.Prep

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

theorem providesGoursat [SolveAPI] : GoursatAPI where
  exists_order := finite_order
  unique := unique
  thin := thin_order
  smooth := smooth_order

end Pulse.AP.Prep
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.AP.Prep.providesGoursat
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
