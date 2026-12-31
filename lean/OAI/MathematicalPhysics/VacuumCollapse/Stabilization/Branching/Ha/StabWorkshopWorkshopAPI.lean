module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopResponseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopGlueAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Workshop

Modules for wave evolution machines on chambers
(see also RenewalAPI for transfers from torus estimates).

Contract classes (in Ha):
* RunAPI: IVP
* DelayAPI: delay terms; comparison
* BoxAPI: box estimates and time-regularity bootstrap
* ResponseAPI: reset inverse and restoration
* StateAPI: gauges and smoothing
* GridAPI: consequences of period slab power bounds
-/

set_option autoImplicit false

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
