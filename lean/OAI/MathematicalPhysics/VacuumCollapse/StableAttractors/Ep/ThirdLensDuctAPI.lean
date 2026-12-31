module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctGood
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensAround

-- internal

/-! Main duct theorem (Far.1, Beam.3). -/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

/-- Main duct theorem; for further estimates see Track, DuctGeoAPI. -/
theorem goodDucts : Usually GoodDucts := /-impl-/
  Lens.built_all.mono fun d => ⟨fun i w => (d _ w i).toDuctGood⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
