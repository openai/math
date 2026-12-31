module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.SecLinear
public import OAI.NumberTheory.Langlands.AG.QC.TensorIso

/-!
# Tensor product of sections
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Sec

open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k}
  {M M' N N' : QC X}

/-- Tensor product of sections. -/
def tensor (s : M.Sec) (t : N.Sec) : (M.tensor N).Sec where
  eval x := s.eval x ⊗ₜ t.eval x
  naturality _ _ := by rw [tensor_map_tmul, naturality, naturality]

@[simp] lemma eval_tensor (s : M.Sec) (t : N.Sec) (x : X A) :
    (s.tensor t).eval x = s.eval x ⊗ₜ t.eval x := rfl

lemma pull_tensor (f : Y ⟶ X) (s : M.Sec) (t : N.Sec) :
    (s.tensor t).pull f = (s.pull f).tensor (t.pull f) := rfl

lemma map_tensorHom (f : M ⟶ M') (g : N ⟶ N') (s : M.Sec) (t : N.Sec) :
    (s.tensor t).map (tensorHom f g) = (s.map f).tensor (t.map g) := rfl

lemma map_tensorComm (s : M.Sec) (t : N.Sec) :
    (s.tensor t).map (tensorComm M N).hom = t.tensor s := rfl

lemma map_tensorAssoc (s : M.Sec) (t : N.Sec) (u : M'.Sec) :
    ((s.tensor t).tensor u).map (tensorAssoc _ _ _).hom = s.tensor (t.tensor u) := rfl

/-- Multiply by a section on the right. -/
def right (t : N.Sec) (M : QC X) : M ⟶ M.tensor N where
  app x m := m ⊗ₜ t.eval x
  app_add _ _ _ := TensorProduct.add_tmul ..
  app_smul _ _ _ := (TensorProduct.smul_tmul' ..).symm
  naturality _ _ _ := by rw [tensor_map_tmul, naturality]

/-- Multiply by a section on the left. -/
def left (s : M.Sec) (N : QC X) : N ⟶ M.tensor N where
  app x n := s.eval x ⊗ₜ n
  app_add _ _ _ := TensorProduct.tmul_add ..
  app_smul _ _ _ := TensorProduct.tmul_smul ..
  naturality _ _ _ := by rw [tensor_map_tmul, naturality]

@[simp] lemma right_app (t : N.Sec) (x : X A) (m : M.obj x) :
    (t.right M).app x m = m ⊗ₜ t.eval x := rfl

@[simp] lemma left_app (s : M.Sec) (x : X A) (n : N.obj x) :
    (s.left N).app x n = s.eval x ⊗ₜ n := rfl

lemma map_right (t : N.Sec) (s : M.Sec) : s.map (t.right M) = s.tensor t := rfl

lemma map_left (s : M.Sec) (t : N.Sec) : t.map (s.left N) = s.tensor t := rfl

@[reassoc] lemma right_naturality (t : N.Sec) (f : M ⟶ M') :
    f ≫ t.right M' = t.right M ≫ tensorHom f (𝟙 N) := rfl

lemma right_map (t : N.Sec) (g : N ⟶ N') (M : QC X) :
    (t.map g).right M = t.right M ≫ tensorHom (𝟙 M) g := rfl

lemma pull_right (f : Y ⟶ X) (t : N.Sec) (M : QC X) :
    (QC.pull f).map (t.right M) = (t.pull f).right ((QC.pull f).obj M) := rfl

@[reassoc] lemma left_naturality (s : M.Sec) (g : N ⟶ N') :
    g ≫ s.left N' = s.left N ≫ tensorHom (𝟙 M) g := rfl

lemma left_map (s : M.Sec) (f : M ⟶ M') (N : QC X) :
    (s.map f).left N = s.left N ≫ tensorHom f (𝟙 N) := rfl

lemma pull_left (f : Y ⟶ X) (s : M.Sec) (N : QC X) :
    (QC.pull f).map (s.left N) = (s.pull f).left ((QC.pull f).obj N) := rfl

@[simp] lemma zero_tensor (M : QC X) (t : N.Sec) : tensor (0 : M.Sec) t = 0 :=
  map_zero_sec (t.right M)

@[simp] lemma tensor_zero (s : M.Sec) (N : QC X) : s.tensor (0 : N.Sec) = 0 :=
  map_zero_sec (s.left N)

lemma add_tensor (s s' : M.Sec) (t : N.Sec) :
    (s + s').tensor t = s.tensor t + s'.tensor t :=
  map_add_sec (t.right M) s s'

lemma tensor_add (s : M.Sec) (t t' : N.Sec) :
    s.tensor (t + t') = s.tensor t + s.tensor t' :=
  map_add_sec (s.left N) t t'

lemma smul_tensor (r : k) (s : M.Sec) (t : N.Sec) :
    (r • s).tensor t = r • s.tensor t :=
  map_smul_sec (t.right M) r s

lemma tensor_smul (s : M.Sec) (r : k) (t : N.Sec) :
    s.tensor (r • t) = r • s.tensor t :=
  map_smul_sec (s.left N) r t

/-- Bilinear tensor product. -/
def tensorBilin (M N : QC X) : M.Sec →ₗ[k] N.Sec →ₗ[k] (M.tensor N).Sec where
  toFun s := mapL (s.left N)
  map_add' s s' := LinearMap.ext (add_tensor s s')
  map_smul' r s := LinearMap.ext (smul_tensor r s)

@[simp] lemma tensorBilin_apply (s : M.Sec) (t : N.Sec) :
    tensorBilin M N s t = s.tensor t := rfl

/-- The tensor product map on sections. -/
def tensorLinear (M N : QC X) : M.Sec ⊗[k] N.Sec →ₗ[k] (M.tensor N).Sec :=
  TensorProduct.lift (tensorBilin M N)

@[simp] lemma tensorLinear_tmul (s : M.Sec) (t : N.Sec) :
    tensorLinear M N (s ⊗ₜ t) = s.tensor t := rfl

end QC.Sec
end OAI.NumberTheory.Langlands.AG
