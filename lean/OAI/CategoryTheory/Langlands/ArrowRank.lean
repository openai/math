module

public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Rank of tensor product -/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

theorem rk_tensor_map {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
    {X Y Z W : C} (f : Mor X Y) (g : Mor Z W) :
    (len C).rk (f ⊗ₐ g) = (len C).rk f * (len C).rk g := by
  have e : f ⊗ₐ g = (tRight Z).map f.factor ≫ₐ
      (tLeft f.range.obj).map g ≫ₐ (tRight W).map f.range.incl := by
    change _ = (f.factor ⊗ₐ aid _) ≫ₐ (aid _ ⊗ₐ g) ≫ₐ (f.range.incl ⊗ₐ aid _)
    rw [← tMap_seq, ← tMap_seq]
    simp
  rw [e, (len C).rk_epic_seq ((tRight_exact Z).map_epic f.factor_epic),
    (len C).rk_seq_monic _ ((tRight_exact W).map_monic f.range.incl_monic),
    (tLeft_scales _).rk_mul]
  rfl

end OAI.CategoryTheory.Langlands

