module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Stream
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Sharp.Sharpness

/-!
# Sharpness of the density threshold
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model

theorem sharpness : Sharpness := by
  exact BSD.P5.Recovery.Model.Sharp.result

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
