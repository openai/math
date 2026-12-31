module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.AbelConcrete

/-!
# Biexact tensor
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

/-- Biexact tensor. -/
class TensorExact (C : Ac) [Abel C] [SemTensor C] : Prop where
  tLeft_exact : ∀ X : C, (tLeft X).Exact
  tRight_exact : ∀ X : C, (tRight X).Exact

export TensorExact (tLeft_exact tRight_exact)

end OAI.CategoryTheory.Langlands
