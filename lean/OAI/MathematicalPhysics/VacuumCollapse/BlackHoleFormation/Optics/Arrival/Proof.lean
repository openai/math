module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Barrier
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Compact
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Ranking
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Transverse

/-!
# Providers for the earliest arrivals API
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

namespace Optics.Arrival

theorem provider
    [Cyl.ScriConeAPI] [Cyl.BarrierAPI] [Cyl.GeneratorAPI] [Cyl.ChronStableAPI]
    [Cyl.CausalStableAPI] [Cyl.TravelAPI] [Cyl.VariationAPI] [Cyl.TransverseAPI]
    [Cyl.CompactAPI] [Cyl.LiftAPI] [Cyl.FrontAPI] [Cyl.CutAPI] [Cyl.CutStableAPI]
    [Cyl.EdgeAPI] : Cyl.API := by
  constructor <;> assumption

end Optics.Arrival

namespace Assembly.Main

attribute [scoped instance]
  BlackHoleFormation.Optics.Arrival.Cone.provider
  BlackHoleFormation.Optics.Arrival.Barrier.provider
  BlackHoleFormation.Optics.Arrival.Generator.provider
  BlackHoleFormation.Optics.Arrival.ChronStable.provider
  BlackHoleFormation.Optics.Arrival.CausalStable.provider
  BlackHoleFormation.Optics.Arrival.Travel.provider
  BlackHoleFormation.Optics.Arrival.Variation.provider
  BlackHoleFormation.Optics.Arrival.Transverse.provider
  BlackHoleFormation.Optics.Arrival.Compact.provider
  BlackHoleFormation.Optics.Arrival.Lift.provider
  BlackHoleFormation.Optics.Arrival.Front.provider
  BlackHoleFormation.Optics.Arrival.Cut.provider
  BlackHoleFormation.Optics.Arrival.CutStable.provider
  BlackHoleFormation.Optics.Arrival.Edge.provider
  BlackHoleFormation.Optics.Arrival.provider

end Assembly.Main

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
