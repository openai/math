module

public import OAI.NumberTheory.Langlands.DG.Whisk
public import OAI.NumberTheory.Langlands.DG.SwapDiag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Transpose of the enhanced composition operation: dependence of precomposition
on its functor. Gives enhanced transformations between precomposition functors.
-/

-- Performance for projections at deeply nested diagram categories
set_option backward.isDefEq.lazyProjDelta false

open CategoryTheory

theorem vert_obj {K : Shape} {D : DGCat} (i : K.Obj) (x : Diag K D) :
    (vert D i).obj x = x.ob i := rfl

variable (K : Shape) (C D : DGCat.{0})

def preFunctor : Enh (K ⤇ C) ((C ⇉ D).bar ⤇ (K ⤇ D)) :=
  (swapDiag _ _ _).obj (postFunctor K C D).enh

theorem preFunctor_ob (x : Diag K C) :
    (preFunctor K C D).ob x = (x.pre D).enh := by
  rw [preFunctor,← vert_postFunctor,Strict.comp_enh,Strict.enh_comp,
    ← vert_obj,← Strict.comp_obj,vert_swap]

variable {K C D}

theorem vert_preFunctor (K : Shape) (F : Enh C D) :
    ((vert (K ⤇ D) (K := (C ⇉ D).bar) F).post (K ⤇ C).bar).obj (preFunctor K C D) =
      F.post K := by
  rw [preFunctor,← Strict.comp_obj,post_vert_swap,vert_obj,Strict.enh_ob,
    postFunctor_obj]


variable (D) {x y z : Diag K C}

def pre2 (α : x ⟶ y) : (x.pre D).enh ⟶ (y.pre D).enh :=
  Aligned.adjust ((preFunctor K C D).h.map α)
    (preFunctor_ob K C D x) (preFunctor_ob K C D y)

theorem pre2_aligned (α : x ⟶ y) :
    Aligned (pre2 D α) ((preFunctor K C D).h.map α) :=
  Aligned.adj _ _ _

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

theorem pre2_id (x : Diag K C) : pre2 D (𝟙 x) = 𝟙 (x.pre D).enh := by
  apply Aligned.eq
  refine (pre2_aligned ..).trans ((Aligned.of_eq (CategoryTheory.Functor.map_id ..)).trans ?_)
  exact Aligned.id (preFunctor_ob K C D x)

theorem pre2_comp (α : x ⟶ y) (β : y ⟶ z) :
    pre2 D (α ≫ β) = pre2 D α ≫ pre2 D β := by
  apply Aligned.eq
  refine (pre2_aligned ..).trans ((Aligned.of_eq (Functor.map_comp ..)).trans ?_)
  exact ((pre2_aligned ..).comp (pre2_aligned ..)).symm

theorem pre2_add (α β : x ⟶ y) :
    pre2 D (α + β) = pre2 D α + pre2 D β := by
  apply Aligned.eq
  refine (pre2_aligned ..).trans ((Aligned.of_eq (Functor.map_add ..)).trans ?_)
  exact ((pre2_aligned ..).add (pre2_aligned ..)).symm

instance (α : x ⟶ y) [IsIso α] : IsIso (pre2 D α) :=
  ⟨pre2 D (inv α), by rw [← pre2_comp,IsIso.hom_inv_id,pre2_id],
    by rw [← pre2_comp,IsIso.inv_hom_id,pre2_id]⟩

variable {D}

theorem atV_pre2 (α : x ⟶ y) (F : Enh C D) :
    atV (pre2 D α) F = postMap F α := by
  apply Aligned.eq
  refine ((pre2_aligned ..).vertex F).trans ?_
  refine (Aligned.of_eq (Strict.post_h_map ..).symm).trans ?_
  exact (Aligned.enh (vert_preFunctor K F) α).trans (postMap_aligned ..).symm

end OAI.NumberTheory.Langlands.DG
