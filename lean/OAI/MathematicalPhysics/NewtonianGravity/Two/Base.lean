module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.BaseSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Wave.Exterior
import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.Peeling
import OAI.MathematicalPhysics.NewtonianGravity.Two.Quasi
import OAI.MathematicalPhysics.NewtonianGravity.Two.Base.ParaEnd
import OAI.MathematicalPhysics.NewtonianGravity.Two.Base.WavePort

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Base

/-- Ports near infinity, and the quasianalyticity laws. -/
public theorem spec : Spec := by
  have := qaLaws
  exact ⟨qaLaws, para (Peel.peeling qaEndSpec) Osc.spec, wave Wave.spec⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Base
