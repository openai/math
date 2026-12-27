module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Fly

/-!
# Cargo

Every integral vector of this lattice flies.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
open Columns P2

/-- Every integral vector flies, without requiring any exact augmentations. -/
public abbrev Cargo (R : Realization) [R.World] (P : SectorRep) : Prop :=
  ∀ v, Fly R P v ∅

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
