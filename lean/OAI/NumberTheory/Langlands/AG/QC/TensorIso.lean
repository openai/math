module

public import OAI.NumberTheory.Langlands.AG.QC.Unit
public import OAI.NumberTheory.Langlands.AG.QC.Tensor
public import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tensor coherence isomorphisms
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y : Space k}
  {M N P : QC X} {A : CommAlgCat.{0} k} {x : X A}

/-- Tensor unit on the left. -/
def tensorLid (M : QC X) : (unit X).tensor M ≅ M :=
  isoOfEquiv (fun x => TensorProduct.lid _ (M.obj x)) (by
    intro A B x y φ h t
    induction t using tensor_induction with
    | zero => simp
    | add _ _ ha hb => simp [ha, hb]
    | tmul => exact (M.map_smul' φ h _ _).symm)

@[simp] lemma tensorLid_hom_tmul (a : A) (m : M.obj x) :
    (tensorLid M).hom.app x (a ⊗ₜ m) = a • m := rfl

@[simp] lemma tensorLid_inv_app (m : M.obj x) :
    (tensorLid M).inv.app x m = (1 : A) ⊗ₜ m := rfl

/-- Tensor unit on the right. -/
def tensorRid (M : QC X) : M.tensor (unit X) ≅ M :=
  isoOfEquiv (fun x => TensorProduct.rid _ (M.obj x)) (by
    intro A B x y φ h t
    induction t using tensor_induction with
    | zero => simp
    | add _ _ ha hb => simp [ha, hb]
    | tmul => exact (M.map_smul' φ h _ _).symm)

@[simp] lemma tensorRid_hom_tmul (m : M.obj x) (a : A) :
    (tensorRid M).hom.app x (m ⊗ₜ a) = a • m := rfl

@[simp] lemma tensorRid_inv_app (m : M.obj x) :
    (tensorRid M).inv.app x m = m ⊗ₜ (1 : A) := rfl

/-- Tensor commutation. -/
def tensorComm (M N : QC X) : M.tensor N ≅ N.tensor M :=
  isoOfEquiv (fun x => TensorProduct.comm _ (M.obj x) (N.obj x)) (by
    intro A B x y φ h t
    induction t using tensor_induction with
    | zero => simp
    | add _ _ ha hb => simp [ha, hb]
    | tmul => rfl)

@[simp] lemma tensorComm_hom_tmul (m : M.obj x) (n : N.obj x) :
    (tensorComm M N).hom.app x (m ⊗ₜ n) = n ⊗ₜ m := rfl

@[simp] lemma tensorComm_inv_tmul (n : N.obj x) (m : M.obj x) :
    (tensorComm M N).inv.app x (n ⊗ₜ m) = m ⊗ₜ n := rfl

@[elab_as_elim]
lemma tensor_induction₃ {p : ((M.tensor N).tensor P).obj x → Prop}
    (t : ((M.tensor N).tensor P).obj x)
    (zero : p 0) (tmul : ∀ a b c, p ((a ⊗ₜ b) ⊗ₜ c))
    (add : ∀ a b, p a → p b → p (a+b)) : p t := by
  refine tensor_induction t zero (fun u c => ?_) add
  induction u using tensor_induction with
  | zero => simpa using zero
  | add _ _ ha hb => rw [TensorProduct.add_tmul]; exact add _ _ ha hb
  | tmul => exact tmul ..

/-- Tensor reassociation. -/
def tensorAssoc (M N P : QC X) :
    (M.tensor N).tensor P ≅ M.tensor (N.tensor P) :=
  isoOfEquiv (fun x => TensorProduct.assoc _ (M.obj x) (N.obj x) (P.obj x)) (by
    intro A B x y φ h t
    induction t using tensor_induction₃ with
    | zero => simp
    | add _ _ ha hb => simp [ha, hb]
    | tmul => rfl)

@[simp] lemma tensorAssoc_hom_tmul (m : M.obj x) (n : N.obj x) (p : P.obj x) :
    (tensorAssoc M N P).hom.app x ((m ⊗ₜ n) ⊗ₜ p) = m ⊗ₜ (n ⊗ₜ p) := rfl

@[simp] lemma tensorAssoc_inv_tmul (m : M.obj x) (n : N.obj x) (p : P.obj x) :
    (tensorAssoc M N P).inv.app x (m ⊗ₜ (n ⊗ₜ p)) = (m ⊗ₜ n) ⊗ₜ p := rfl

lemma tensor_hom_ext₃ {Q : QC X} {f g : (M.tensor N).tensor P ⟶ Q}
    (h : ∀ A (x : X A) (m : M.obj x) (n : N.obj x) (p : P.obj x),
      f.app x ((m ⊗ₜ n) ⊗ₜ p) = g.app x ((m ⊗ₜ n) ⊗ₜ p)) : f = g := by
  ext A x t
  induction t using tensor_induction₃ with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | tmul => apply h

variable {M' N' P' : QC X}

@[reassoc]
lemma tensorLid_natural (f : M ⟶ M') :
    tensorHom (𝟙 (unit X)) f ≫ (tensorLid M').hom = (tensorLid M).hom ≫ f :=
  tensor_hom_ext fun _ _ _ _ => (f.app_smul ..).symm

@[reassoc]
lemma tensorRid_natural (f : M ⟶ M') :
    tensorHom f (𝟙 (unit X)) ≫ (tensorRid M').hom = (tensorRid M).hom ≫ f :=
  tensor_hom_ext fun _ _ _ _ => (f.app_smul ..).symm

@[reassoc]
lemma tensorComm_natural (f : M ⟶ M') (g : N ⟶ N') :
    tensorHom f g ≫ (tensorComm M' N').hom = (tensorComm M N).hom ≫ tensorHom g f :=
  tensor_hom_ext fun _ _ _ _ => rfl

@[reassoc]
lemma tensorAssoc_natural (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') :
    tensorHom (tensorHom f g) h ≫ (tensorAssoc M' N' P').hom =
      (tensorAssoc M N P).hom ≫ tensorHom f (tensorHom g h) :=
  tensor_hom_ext₃ fun _ _ _ _ _ => rfl

end QC

end OAI.NumberTheory.Langlands.AG
