module

public import OAI.NumberTheory.Langlands.DG.DegInd
public import Mathlib.LinearAlgebra.TensorProduct.Associator

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-! Associator of complexes. -/

namespace Gr

variable (A B C : Gr)

def assoc : (A.tensor B).tensor C ≃ₗ[ℚ] A.tensor (B.tensor C) :=
  TensorProduct.assoc ℚ A B C

@[simp] theorem assoc_pair (x y z) :
    assoc A B C (pair (pair x y) z) = pair x (pair y z) :=
  TensorProduct.assoc_tmul x y z

variable {A B C}

@[elab_as_elim] theorem left3
    {motive : (A.tensor B).tensor C → Prop} (x : (A.tensor B).tensor C)
    (triple : ∀ i a, Deg i a → ∀ j b, Deg j b → ∀ k c, Deg k c →
      motive (pair (pair a b) c))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  induction x using tensor_induction with
  | pair _ x hx _ _ hc =>
    clear hx
    induction x using tensor_induction with
    | pair _ _ ha _ _ hb => exact triple _ _ ha _ _ hb _ _ hc
    | add _ _ h k => rw [map_add,LinearMap.add_apply]; exact add _ _ h k
  | add _ _ h k => exact add _ _ h k

@[elab_as_elim] theorem right3
    {motive : A.tensor (B.tensor C) → Prop} (x : A.tensor (B.tensor C))
    (triple : ∀ i a, Deg i a → ∀ j b, Deg j b → ∀ k c, Deg k c →
      motive (pair a (pair b c)))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  obtain ⟨x,rfl⟩ := (assoc A B C).surjective x

  induction x using left3 with
  | triple _ _ ha _ _ hb _ _ hc =>
    rw [assoc_pair]; exact triple _ _ ha _ _ hb _ _ hc
  | add _ _ h k => rw [map_add]; exact add _ _ h k

theorem assoc_wt (x : (A.tensor B).tensor C) :
    (A.tensor (B.tensor C)).wt (assoc A B C x) =
      assoc A B C (((A.tensor B).tensor C).wt x) := by
  induction x using left3 with
  | triple _ _ ha _ _ hb _ _ hc =>
    rw [assoc_pair,ha.pair (hb.pair hc),(ha.pair hb).pair hc,
      map_smul,assoc_pair,add_assoc]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]

end Gr

namespace Ch
variable (A B C : Ch)

theorem assoc_d (x : (A.tensor B).tensor C) :
    (A.tensor (B.tensor C)).d (Gr.assoc A B C x) =
      Gr.assoc A B C (((A.tensor B).tensor C).d x) := by
  induction x using Gr.left3 with
  | triple _ _ ha _ _ hb _ _ hc =>
    rw [Gr.assoc_pair,d_pair _ _ ha,d_pair _ _ hb,
      d_pair _ _ (ha.pair hb),d_pair _ _ ha]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      Gr.assoc_pair,smul_add,smul_smul,add_assoc,sign_add]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]

def assoc : Chain ((A.tensor B).tensor C) (A.tensor (B.tensor C)) where
  val := Gr.assoc A B C
  deg := by
    intro n x hx
    change Deg n (Gr.assoc _ _ _ x)
    rw [Deg,Gr.assoc_wt,hx,map_smul]
  d := assoc_d A B C

def unassoc : Chain (A.tensor (B.tensor C)) ((A.tensor B).tensor C) where
  val := (Gr.assoc A B C).symm
  deg := by
    intro n x hx
    change Deg n ((Gr.assoc _ _ _).symm x)
    rw [Deg]
    apply (Gr.assoc _ _ _).injective
    rw [← Gr.assoc_wt,map_smul,LinearEquiv.apply_symm_apply]
    exact hx
  d x := by
    change ((A.tensor B).tensor C).d ((Gr.assoc _ _ _).symm x) =
      (Gr.assoc _ _ _).symm _
    apply (Gr.assoc _ _ _).injective
    rw [← assoc_d,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem unassoc_pair (x y z) :
    unassoc A B C (Gr.pair x (Gr.pair y z)) = Gr.pair (Gr.pair x y) z := by
  rw [← Gr.assoc_pair]
  exact (Gr.assoc _ _ _).symm_apply_apply _

end Ch
end OAI.NumberTheory.Langlands.DG
