module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.TensorLaws
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Full

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

public theorem exists_tensorLaws : Nonempty (TensorLaws model) := by
  exact ⟨Stable.full.tensor⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside
