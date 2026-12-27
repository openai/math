module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels.Pixels
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels.Distances

/-!
# Separated clusters, finite resolution and kth-pole distances
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels

theorem results : Results := by
  exact ⟨clusters, resolution, distances⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels
