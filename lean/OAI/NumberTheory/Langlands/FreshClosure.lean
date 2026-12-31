module

public import OAI.NumberTheory.Langlands.FreshTheorem.Fresh
import OAI.NumberTheory.Langlands.FreshProof
import OAI.NumberTheory.Langlands.MaxUnram

/-!
Closure: quadratic extensions at a fresh place.
-/

public section

namespace OAI.NumberTheory.Langlands

theorem freshTheorem : FreshTheorem := by
  apply freshTheorem_of_normLift
  intro v z hz
  obtain ⟨y,hy⟩ := exists_norm_eq_maxUnram hz
  exact ⟨y,hy.symm⟩

end OAI.NumberTheory.Langlands
