module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Box.BoxBuild

/-!
# Existence of postboxes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf

theorem has_box {X : Type} [TopologicalSpace X] (A : Sheaf X) :
    ∃ D, ∃ d : DR A D, Box d := by
  exact Box.build A

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
