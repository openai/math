module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon.ScalarKernel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyJetIntegral

/-!
# Compact integral input for carillon kernel
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon

set_option autoImplicit false

public section

lemma providesGate : Gate where
  polar h := (h.mono (Set.subset_univ _)).integral nat_le_infty
  time _ h := (h.mono (Set.subset_univ _)).intervalIntegral nat_le_infty

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Carillon.providesGate

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon
