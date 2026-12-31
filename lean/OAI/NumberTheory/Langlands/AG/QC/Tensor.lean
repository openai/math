module

public import OAI.NumberTheory.Langlands.AG.QC.Basic
public import OAI.NumberTheory.Langlands.IsBC.MapTensor

/-!
# Tensor product of quasi-coherent modules

Pointwise tensor. Commutes strictly with pullback.

Use `m ⊗ₜ[A] n` (or `QC.tmul m n` to infer the scalar) at a point.
`QC.tensor_induction` works for expressions originally typed as
`(M.tensor N).obj x`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y : Space k}

/-- Tensor product. -/
@[instance_reducible]
def tensor (M N : QC X) : QC X where
  obj {A} x := ModuleCat.of A (M.obj x ⊗[A] N.obj x)
  map φ h := TensorProduct.map (M.mapL φ h) (N.mapL φ h)
  map_add' φ h := (TensorProduct.map (M.mapL φ h) (N.mapL φ h)).map_add
  map_smul' φ h := (TensorProduct.map (M.mapL φ h) (N.mapL φ h)).map_smulₛₗ
  map_id x t := by
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add, ha, hb]
    | tmul => simp only [TensorProduct.map_tmul, mapL_apply, map_id]
  map_map φ ψ h g t := by
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul => simp only [TensorProduct.map_tmul, mapL_apply, map_map]
  isBC' φ h := (M.isBC φ h).tensor (N.isBC φ h)

variable {M M' M'' N N' N'' P : QC X}
  {A B : CommAlgCat.{0} k} {x : X A} {y : X B}

lemma tensor_obj (M N : QC X) (x : X A) :
    (M.tensor N).obj x = ModuleCat.of A (M.obj x ⊗[A] N.obj x) := rfl

lemma tensor_map (M N : QC X) (φ : A ⟶ B) (h : X.map φ x = y)
    (t : (M.tensor N).obj x) :
    (M.tensor N).map φ h t = TensorProduct.map (M.mapL φ h) (N.mapL φ h) t := rfl

@[simp] lemma tensor_map_tmul (φ : A ⟶ B) (h : X.map φ x = y)
    (m : M.obj x) (n : N.obj x) :
    (M.tensor N).map φ h (m ⊗ₜ n) = M.map φ h m ⊗ₜ N.map φ h n := rfl

/-- Pure tensor. -/
abbrev tmul (m : M.obj x) (n : N.obj x) : (M.tensor N).obj x :=
  m ⊗ₜ n

@[simp] lemma tmul_def (m : M.obj x) (n : N.obj x) :
    tmul m n = m ⊗ₜ n := rfl

@[elab_as_elim]
lemma tensor_induction {p : (M.tensor N).obj x → Prop} (t : (M.tensor N).obj x)
    (zero : p 0) (tmul : ∀ m n, p (m ⊗ₜ n))
    (add : ∀ a b, p a → p b → p (a+b)) : p t := by
  rw [← zero_add t]
  apply add 0 t zero
  exact TensorProduct.inductionOn t tmul add

lemma tensor_hom_ext {f g : M.tensor N ⟶ P}
    (h : ∀ A (x : X A) (m : M.obj x) (n : N.obj x),
      f.app x (m ⊗ₜ n) = g.app x (m ⊗ₜ n)) : f = g := by
  ext A x t
  induction t using tensor_induction with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | tmul => apply h

/-- Tensor product on morphisms. -/
def tensorHom (f : M ⟶ M') (g : N ⟶ N') : M.tensor N ⟶ M'.tensor N' :=
  Hom.mk' (fun x => TensorProduct.map (f.appL x) (g.appL x)) fun φ h t => by
    induction t using tensor_induction with
    | zero => simp
    | add _ _ ha hb => simp [ha, hb]
    | tmul =>
      simp only [tensor_obj, tensor_map_tmul, TensorProduct.map_tmul,
        Hom.appL_apply, Hom.naturality]

lemma tensorHom_app (f : M ⟶ M') (g : N ⟶ N') (t : (M.tensor N).obj x) :
    (tensorHom f g).app x t = TensorProduct.map (f.appL x) (g.appL x) t := rfl

@[simp] lemma tensorHom_app_tmul (f : M ⟶ M') (g : N ⟶ N')
    (m : M.obj x) (n : N.obj x) :
    (tensorHom f g).app x (m ⊗ₜ n) = f.app x m ⊗ₜ g.app x n := rfl

@[simp] lemma tensorHom_id (M N : QC X) :
    tensorHom (𝟙 M) (𝟙 N) = 𝟙 (M.tensor N) :=
  tensor_hom_ext fun _ _ _ _ => rfl

lemma tensorHom_comp (f : M ⟶ M') (g : N ⟶ N') (f' : M' ⟶ M'') (g' : N' ⟶ N'') :
    tensorHom (f ≫ f') (g ≫ g') = tensorHom f g ≫ tensorHom f' g' :=
  tensor_hom_ext fun _ _ _ _ => rfl

/-- Tensor product of isomorphisms. -/
@[simps hom inv]
def tensorIso (e : M ≅ M') (e' : N ≅ N') : M.tensor N ≅ M'.tensor N' where
  hom := tensorHom e.hom e'.hom
  inv := tensorHom e.inv e'.inv
  hom_inv_id := by simp [← tensorHom_comp]
  inv_hom_id := by simp [← tensorHom_comp]

lemma pull_tensor (f : Y ⟶ X) (M N : QC X) :
    (pull f).obj (M.tensor N) = ((pull f).obj M).tensor ((pull f).obj N) := rfl

lemma pull_tensorHom (f : Y ⟶ X) (g : M ⟶ M') (h : N ⟶ N') :
    (pull f).map (tensorHom g h) = tensorHom ((pull f).map g) ((pull f).map h) := rfl

section
variable
  (d : ∀ {A} (x : X A), M.obj x →ₗ[A] N.obj x →ₗ[A] P.obj x)
  (hd : ∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y)
    (m : M.obj x) (n : N.obj x),
    d y (M.map φ h m) (N.map φ h n) = P.map φ h (d x m n))

include hd

/-- Morphism out of a tensor product. -/
def tensorLift : M.tensor N ⟶ P :=
  Hom.mk' (fun x => TensorProduct.lift (d x)) fun φ h t => by
    induction t using tensor_induction with
    | zero => simp
    | add _ _ ha hb => simp [ha, hb]
    | tmul => exact hd φ h _ _

@[simp] lemma tensorLift_app_tmul (m : M.obj x) (n : N.obj x) :
    (tensorLift d hd).app x (m ⊗ₜ n) = d x m n := rfl

end

end QC

end OAI.NumberTheory.Langlands.AG
