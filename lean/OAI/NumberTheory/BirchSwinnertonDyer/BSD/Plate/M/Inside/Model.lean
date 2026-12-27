module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Full

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

/-- The canonical model of M. -/
public noncomputable def model : Core := by
  exact Stable.full.core

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside
