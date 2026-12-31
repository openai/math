module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Results
public import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus
public import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Two

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

theorem fullEncounter : FullEncounterTheorem :=
  Results.encounter Two.Results.epoch Two.commonSection

/-- **Observation and steering**. -/
theorem encounter : EncounterTheorem :=
  fullEncounter.encounter

theorem crossingAPI : CrossingAPI :=
  Results.crossing Two.Results.epoch

theorem encounterRegularity : EncounterRegularity :=
  encounterRegularity_of crossingAPI

end OAI.MathematicalPhysics.NewtonianGravity.Three
