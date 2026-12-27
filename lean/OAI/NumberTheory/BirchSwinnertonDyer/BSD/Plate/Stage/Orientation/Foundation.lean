module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Calibration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Suspension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.SmoothCalibration

public section

/-! Existential inputs to [Point](../../Point.lean). -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation

/-- Euclidean template by iterated suspension. -/
theorem template (n : ℕ) : Template n := by
  exact template_impl n

/-- Existence of a calibration by smooth integration. -/
theorem exists_calibration : Nonempty Calibration := by
  exact ⟨smoothCalibration⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation
