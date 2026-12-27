module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Cotensor (sum of cylinders)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD.P2.H

open SharedCat Functor.LaxMonoidal

variable {A : Arith} {X Y Z X' Y' : A.C}

def orCut (U : Cut X) (V : Cut Y) :=
  U ⊗ₖ (⊤ : Cut Y) ⊔ (⊤ : Cut X) ⊗ₖ V

theorem orCut_mono {U U' : Cut X} {V V' : Cut Y} (hu : U ≤ U') (hv : V ≤ V') :
    orCut U V ≤ orCut U' V' :=
  sup_le_sup (tensorCut_mono hu le_rfl) (tensorCut_mono le_rfl hv)

theorem orCut_sup_sup (U U' : Cut X) (V V' : Cut Y) :
    orCut (U ⊔ U') (V ⊔ V') = orCut U V ⊔ orCut U' V' := by
  unfold orCut
  rw [sup_tensorCut, tensorCut_sup]
  ac_rfl

theorem orCut_sup_left (U U' : Cut X) (V : Cut Y) :
    orCut (U ⊔ U') V = orCut U V ⊔ orCut U' V := by
  rw [← orCut_sup_sup, sup_idem]

theorem orCut_sup_right (U : Cut X) (V V' : Cut Y) :
    orCut U (V ⊔ V') = orCut U V ⊔ orCut U V' := by
  rw [← orCut_sup_sup, sup_idem]

theorem size_orCut (U : Cut X) (V : Cut Y) :
    size (orCut U V) = size U * mass Y + mass X * size V - size U * size V := by
  have h := size_inf_add_size_sup (U ⊗ₖ (⊤ : Cut Y)) ((⊤ : Cut X) ⊗ₖ V)
  rw [← tensorCut_eq_inf, size_tensorCut, size_tensorCut, size_tensorCut,
      size_cut_top, size_cut_top] at h
  unfold orCut
  exact eq_sub_of_add_eq' h

theorem cosize_orCut (U : Cut X) (V : Cut Y) :
    mass (X ⊗ Y) - size (orCut U V) =
      (mass X - size U) * (mass Y - size V) := by
  rw [mass_tensor, size_orCut]; ring

theorem orCut_inf_left (U U' : Cut X) (V : Cut Y) :
    orCut (U ⊓ U') V = orCut U V ⊓ orCut U' V := by
  refine eq_of_le_of_size_le (le_inf (orCut_mono inf_le_left le_rfl)
    (orCut_mono inf_le_right le_rfl)) (le_of_eq ?_)
  have h := size_inf_add_size_sup (orCut U V) (orCut U' V)
  rw [← orCut_sup_left, size_orCut, size_orCut, size_orCut] at h
  rw [size_orCut]
  linear_combination h - (mass Y - size V) * size_inf_add_size_sup U U'

theorem orCut_inf_right (U : Cut X) (V V' : Cut Y) :
    orCut U (V ⊓ V') = orCut U V ⊓ orCut U V' := by
  refine eq_of_le_of_size_le (le_inf (orCut_mono le_rfl inf_le_left)
    (orCut_mono le_rfl inf_le_right)) (le_of_eq ?_)
  have h := size_inf_add_size_sup (orCut U V) (orCut U V')
  rw [← orCut_sup_right, size_orCut, size_orCut, size_orCut] at h
  rw [size_orCut]
  linear_combination h - (mass X - size U) * size_inf_add_size_sup V V'

private lemma pull_μ_orCut (U : Cut X) (V : Cut Y) :
    Subobject.pull (μ A.η X Y) (orCut U V) = U.tensor ⊤ ⊔ (⊤ : Cut X).tensor V := by
  rw [orCut, tensorCut_eq_push, tensorCut_eq_push,
    ← Subobject.push_sup, Subobject.pull_push_of_mono]

theorem pullCut_orCut (f : X ⟶ X') (g : Y ⟶ Y') (U : Cut X') (V : Cut Y') :
    pullCut (f ⊗ₘ g) (orCut U V) = orCut (pullCut f U) (pullCut g V) := by
  apply Subobject.pull_injective (μ A.η X Y)
  rw [pullCut, ← Subobject.pull_comp, ← μ_natural, Subobject.pull_comp,
    pull_μ_orCut, pull_μ_orCut]
  have h := Subobject.kernel_comp (A.η.map f ⊗ₘ A.η.map g) (U.proj ⊗ₘ V.proj)
  rw [tensorHom_comp_tensorHom, Subobject.kernel_tensor, Subobject.kernel_tensor,
    Subobject.kernel_comp, Subobject.kernel_comp, Subobject.kernel_proj,
    Subobject.kernel_proj] at h
  exact h.symm

theorem pushCut_braiding_orCut (U : Cut X) (V : Cut Y) :
    pushCut (β_ _ _).hom (orCut U V) = orCut V U := by
  rw [orCut, orCut, pushCut_sup, pushCut_braiding, pushCut_braiding, sup_comm]

theorem pushCut_associator_orCut (U : Cut X) (V : Cut Y) (W : Cut Z) :
    pushCut (α_ _ _ _).hom (orCut (orCut U V) W) = orCut U (orCut V W) := by
  unfold orCut
  rw [sup_tensorCut, ← tensorCut_top_top X Y, pushCut_sup, pushCut_sup,
    pushCut_associator, pushCut_associator, pushCut_associator, tensorCut_top_top,
    tensorCut_sup, sup_assoc]

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
