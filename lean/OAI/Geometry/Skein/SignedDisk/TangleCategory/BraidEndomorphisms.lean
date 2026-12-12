import OAI.Geometry.Skein.SignedDisk.Generators.MovieSpan
import OAI.Geometry.Skein.SignedDisk.TangleCategory.ElementaryCrossings

/-!
Braid objects have scalar endomorphisms in degree zero.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

theorem braidsAreBricks : BraidsAreBricks :=
  ⟨fun x h => Generators.IsBraid.scalar Generators.generatorLayouts (X := x) h⟩

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
