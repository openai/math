module

public import OAI.NumberTheory.Langlands.Base.Basic

/-!
# Places for arithmetic sensor comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Base

/-- All places designated for the bottom located field. -/
abbrev ground (B : Base) := Set.range (B.place ⊥)

end OAI.NumberTheory.Langlands.Base
