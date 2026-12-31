module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveLawGas

/-!
# Optional speed tweak for modules heavy in Gear estimates

Specialize some recursive instances, for typeclass synthesis. Use in modules
on concrete fields/frames. Like with `Calc.Accelerate`, the usual hazards of
changing instance paths apply; assumes canonical instances. Measure and decide.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear

set_option autoImplicit false

@[expose] public section
noncomputable section

scoped instance (priority := 2000) : Gear Met := inferInstance
scoped instance (priority := 2000) : Gear Vec := inferInstance
scoped instance (priority := 2000) : Gear Cmd := inferInstance
scoped instance (priority := 2000) : Gear Cell := inferInstance
scoped instance (priority := 2000) : Gear Frame := inferInstance

scoped instance (priority := 2000) : Gear.Lawful Met := inferInstance
scoped instance (priority := 2000) : Gear.Lawful Vec := inferInstance
scoped instance (priority := 2000) : Gear.Lawful Cmd := inferInstance
scoped instance (priority := 2000) : Gear.Lawful Cell := inferInstance
scoped instance (priority := 2000) : Gear.Lawful Frame := inferInstance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear
