module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Seed

/-!
# Internal constructor

This handle uses an opaque capsule; `Basic` uses the seed fields.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden

public noncomputable def seed (D : ℕ) [Tall D] : Seed D := by
  exact (Y.capsule D).val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden
