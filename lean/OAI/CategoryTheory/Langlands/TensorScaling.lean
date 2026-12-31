module

public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Tensor functors scale
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

theorem tLeft_scales (X : C) : (tLeft X).Scales (len C X) :=
  ⟨tLeft_exact X, len_tObj X, (len C).nonneg X⟩

theorem tRight_scales (Y : C) : (tRight Y).Scales (len C Y) :=
  ⟨tRight_exact Y, fun X => (len_tObj X Y).trans (mul_comm _ _), (len C).nonneg Y⟩

end OAI.CategoryTheory.Langlands
