module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Higher.Higher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Three89.Three89

/-!
# Independence across the three examples
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Higher

/-- Joint algebraic independence for all three curves. -/
def Example389 : Prop :=
  AlgebraicIndependent (Periods.field 2)
    (fun i : Fin 3 × {m : ℕ // 2 ≤ m} =>
      (![Three89.E, Three89.F0, Three89.F1] i.1).LSeries i.2.val)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Higher
