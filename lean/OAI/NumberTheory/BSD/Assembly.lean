module
public import OAI.NumberTheory.BSD.Statement

set_option autoImplicit false
namespace OAI.NumberTheory.BSD

/-- The two rank bounds suffice. Supply both proofs at final assembly. -/
public theorem of_bounds (upper : EllipticRank.Upper) (lower : Lower) : MainStatement := by
  intro E hE
  obtain ⟨unique, bound⟩ := upper E hE
  refine ⟨unique, ?_⟩
  intro L hL
  obtain ⟨a, ha, hr⟩ := (bound L hL).2
  exact ⟨a, ha, le_antisymm hr (lower E hE L hL a (le_of_eq ha.symm))⟩

end OAI.NumberTheory.BSD
