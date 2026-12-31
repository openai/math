module

public import OAI.NumberTheory.Langlands.DG.Pointwise

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open CategoryTheory Limits

variable {K : Shape} {D : DGCat}

private theorem aux {C : Type*} [Category C] [HasZeroMorphisms C]
    (X : C) (h : IsIso (0 : X ⟶ X)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (0 : X ⟶ X)]
  simp

theorem Diag.isZero_of_ob {f : Diag K D} (h : ∀ i, IsZero (f.ob i)) : IsZero f := by
  refine aux _ (isIso_of_atV _ fun i => ?_)
  rw [show atV (0 : f ⟶ f) i = 𝟙 _ from (h i).eq_of_src _ _]
  infer_instance

end OAI.NumberTheory.Langlands.DG
