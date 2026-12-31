module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Result
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsAProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane.DProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.PProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Fractal.Proof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.TFinal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Machine.TPressure

/-!
# The statistics mechanism

Provides instances of `Stat.StochasticTarget` and `Law.WienerAPI`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

namespace Stat

theorem provide : StochasticTarget :=
  @assemble Law.provideTree Law.provideWiener
    Plane.shadow Plane.dynamics Plane.realization
    Fractal.blockFormula Machine.pressure

end Stat

namespace Assembly.Main

attribute [scoped instance] BlackHoleFormation.Stat.provide

end Assembly.Main

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
