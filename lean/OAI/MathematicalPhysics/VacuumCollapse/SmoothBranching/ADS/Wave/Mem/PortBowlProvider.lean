module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortBowl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapQuad

/-!
# Bowl contract
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

public section

section
open ZoomCalc

theorem bowlProvider [ArcTheory] [ElemTheory] [RibbonTheory]
    [QuadTheory] : BowlTheory :=
  bowlOfUnitary fun hs _ _ hu hv => kip2_qDil hu hv hs.ne'

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.bowlProvider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
