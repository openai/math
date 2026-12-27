module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Backend.ModelImpl

/-!
# Existence of derived models and resolutions
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

theorem exists_resolution (X : Land) (A : Box X) : Nonempty (Resolution A) := by
  exact Backend.exists_resolution A

theorem exists_model (X : Land) : Nonempty (DerivedModel X) := by
  exact Backend.exists_model X

opaque resolution {X} (A : Box X) : Resolution A := Classical.choice (exists_resolution _ _)
opaque universal (X : Land) : DerivedModel X := Classical.choice (exists_model X)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
