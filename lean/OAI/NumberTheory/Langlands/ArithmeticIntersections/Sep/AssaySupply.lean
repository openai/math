module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ShuffleAssay

/-!
# Supply of assays with cancellative grades
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep


/-- Supply of assay categories with cancellative grades. -/
def AssaySupply : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : Type),
    ∃ s : Assay F B, IsLeftCancelMul (Rows.Grade s.C)

lemma AssaySupply.existence (h : AssaySupply) : AssayExistence :=
  fun F _ _ B => ⟨(h F B).choose⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
