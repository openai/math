module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothImpl.SmoothSquare

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

/-- Construction via a colimit of pair periods. -/
theorem exists_smoothPeriod : Nonempty SmoothPeriod := by
  exact ⟨SmoothImpl.smoothPeriod⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
