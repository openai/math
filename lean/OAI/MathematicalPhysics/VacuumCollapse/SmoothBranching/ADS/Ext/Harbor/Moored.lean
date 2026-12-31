module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Iris
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aurora.GeoAurora
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorGLaunchBeacon

/-!
# At the end overlap we have the normalized lit station
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

public section

open Ultra Screen G

class Moored [Request] [Design] [Block] [Iris] [Iris.Mass] [Beacon] [Aurora] : Prop where
  far : ∀ x ∈ Iris.endDom, Beacon.pilot.g x = Iris.star x
  mass : Ev (Aurora.mass = Iris.Mass.value)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
