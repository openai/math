module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Licensed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Registrar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalAPI
public import OAI.NumberTheory.Langlands.Bose.NuAPI
public import OAI.NumberTheory.Langlands.Bose.ScalarAPI
public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.API
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Launch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Conclude
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Finish
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Fund
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Pressure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Instant
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Credits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Gas.Cost

/-!
# Sensor comparison from upstream APIs
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

/-- Combined output: licensed markets, source backgrounds and wide comparison. -/
theorem assemble [VerticalSystem] [TestAPI] [Mask.API] [Registrar]
    [Bose.NuAPI] [Bose.ScalarAPI] [Tensor.SheetAPI] [Tensor.Penalty.Amplify.API] :
    Wide.LicenseTheorem ∧ SourceTheorem ∧ Wide.SensorTheorem := by
  have := Engine.Gas.bridge
  have := Engine.pressureLemma
  have := Engine.creditsLemma
  have := Engine.nullLemma
  have := Engine.zeroLemma
  have := Engine.build
  have := clearing
  have := launch
  exact ⟨this, Wide.sourceTheorem, Wide.sensorTheorem⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
