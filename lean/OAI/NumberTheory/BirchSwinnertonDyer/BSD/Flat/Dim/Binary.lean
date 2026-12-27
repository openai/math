module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-!
# Binary coordinates for lanes

We use vector spaces `Binary n` as lane addresses.
Displacements are translations (+). Cells in a grid may
group many lanes and split addresses as tuples of Binary indices
of different dimensions.

For additional APIs please use separate files to keep this import stable.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

abbrev Binary (n : ℕ) := Fin n → ZMod 2

lemma Binary.card (n : ℕ) : Fintype.card (Binary n) = 2^n := by simp [Binary]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
