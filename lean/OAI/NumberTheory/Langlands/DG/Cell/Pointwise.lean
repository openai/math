module

public import OAI.NumberTheory.Langlands.DG.Cell.Comp
public import OAI.NumberTheory.Langlands.DG.Cell.Range
public import OAI.NumberTheory.Langlands.DG.Cell.PreSolve
public import OAI.NumberTheory.Langlands.DG.AtV

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory

theorem isIso_preChain {C : DGCat} {X Y : C.Obj} (f : C.Z X Y)
    (h : ∀ W, (C.preChain f W).QuasiIso) : IsIso (C.π f) := by
  obtain ⟨g,hg⟩ := (h X 0).surjective (𝟙 X)
  change (C.preChain f X).arr g = 𝟙 X at hg
  rw [C.preChain_arr] at hg
  refine ⟨g,hg,?_⟩
  apply (h Y 0).injective
  change (C.preChain f Y).arr (g ≫ C.π f) = (C.preChain f Y).arr (𝟙 Y)
  rw [C.preChain_arr,C.preChain_arr,← Category.assoc,hg,Category.id_comp,Category.comp_id]

theorem pointwise {C : DGCat} {x y : Diag K C} (f : x ⟶ y)
    (h : ∀ i, IsIso (atV f i)) : IsIso f := by
  obtain ⟨f,rfl⟩ := (K ⤇ C).π_surjective f
  refine isIso_preChain f (fun w => (triangular_pre f w).quasiIso (fun i _ =>
    pre_quasi _ ?_ _))
  rw [← atV_π]
  exact h i

end Cell
end OAI.NumberTheory.Langlands.DG
