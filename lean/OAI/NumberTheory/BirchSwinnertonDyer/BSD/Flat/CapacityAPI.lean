module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.CapacityDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity.Impl

/-! Capacity API. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

/-- In suitable Euclidean dimension one always finds a common-control tensor
with value almost maximal by transportation even though control entropy
is small compared to total bit count. -/
theorem capacity (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ (K : Type) [Field K] [Infinite K]
      (F : TF (EuclideanSpace ℝ (Fin n)) K), F.Triv → F.Realizes → Nonempty (Capacity F ε) := by
  exact Capacity.capacity ε hε

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
