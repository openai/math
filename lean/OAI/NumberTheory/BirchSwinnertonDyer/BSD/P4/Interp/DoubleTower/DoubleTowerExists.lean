module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DoubleTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DoubleTowerExistsImpl

/-!
# Existence of the doubled tower
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp

theorem DoubleTower.exists {W : Site} (P : Pen W) (D : System W) : Nonempty (DoubleTower P D) := by
  exact DoubleTower.exists_impl P D

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
