module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.EdgeLaws
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Full

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

public theorem exists_edgeLaws : Nonempty (EdgeLaws model) := by
  exact ⟨Stable.full.edge⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside
