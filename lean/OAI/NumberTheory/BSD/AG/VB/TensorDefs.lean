module
public import OAI.NumberTheory.BSD.AG.VB.More

/-!
# Tensor product of vector bundle morphisms
-/

@[expose] public section
noncomputable section

open scoped Kronecker

namespace OAI.NumberTheory.BSD.AG.VB

variable {X : Space} {E F E' F' : VB X}

theorem IsMatAt.kronecker {M : Matrix E'.ι E.ι (Val X)} {N : Matrix F'.ι F.ι (Val X)}
    {p} (h : IsMatAt E E' p M) (k : IsMatAt F F' p N) :
    IsMatAt (E.tensor F) (E'.tensor F') p (M ⊗ₖ N) := by
  change MatReg p ((((E'.frame p)⁻¹).val ⊗ₖ ((F'.frame p)⁻¹).val) * (M ⊗ₖ N) *
    ((E.frame p).val ⊗ₖ (F.frame p).val))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  exact fun i j => (h i.1 j.1).mul (k i.2 j.2)

namespace Hom

/-- Tensor product of morphisms. -/
def tensor (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') : E.tensor F ⟶ᵥ E'.tensor F' :=
  IsMat.hom fun p => (f.isMat p).kronecker (g.isMat p)

@[simp] theorem tensor_mat (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    (f.tensor g).mat = f.mat ⊗ₖ g.mat :=
  IsMat.hom_mat _

theorem tensor_pull (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') {Y} (p : AG.Hom Y X) :
    (f.tensor g).pull p = (f.pull p).tensor (g.pull p) := rfl

theorem tensor_fiber (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') (p : Point X) :
    (f.tensor g).fiber p =
      Matrix.toLin' (LinearMap.toMatrix' (f.fiber p) ⊗ₖ LinearMap.toMatrix' (g.fiber p)) := rfl

@[simp] theorem id_tensor_id (E F : VB X) :
    E.id.tensor F.id = (E.tensor F).id := by
  apply mat_injective
  rw [tensor_mat, id_mat, id_mat, id_mat]
  exact Matrix.one_kronecker_one

theorem comp_tensor_comp {E'' F''}
    (f' : E' ⟶ᵥ E'') (f : E ⟶ᵥ E') (g' : F' ⟶ᵥ F'') (g : F ⟶ᵥ F') :
    (f'.comp f).tensor (g'.comp g) = (f'.tensor g').comp (f.tensor g) := by
  apply mat_injective
  simp only [tensor_mat, comp_mat]
  exact Matrix.mul_kronecker_mul ..

@[simp] theorem zero_tensor (g : F ⟶ᵥ F') : (0 : E ⟶ᵥ E').tensor g = 0 := by
  apply mat_injective
  rw [tensor_mat, zero_mat, zero_mat]
  exact Matrix.zero_kronecker _

@[simp] theorem tensor_zero (f : E ⟶ᵥ E') : f.tensor (0 : F ⟶ᵥ F') = 0 := by
  apply mat_injective
  rw [tensor_mat, zero_mat, zero_mat]
  exact Matrix.kronecker_zero _

@[simp] theorem add_tensor (f f' : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    (f + f').tensor g = f.tensor g + f'.tensor g := by
  apply mat_injective
  simp only [tensor_mat, add_mat]
  exact Matrix.add_kronecker ..

@[simp] theorem tensor_add (f : E ⟶ᵥ E') (g g' : F ⟶ᵥ F') :
    f.tensor (g + g') = f.tensor g + f.tensor g' := by
  apply mat_injective
  simp only [tensor_mat, add_mat]
  exact Matrix.kronecker_add ..

@[simp] theorem neg_tensor (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    (-f).tensor g = -(f.tensor g) := by
  rw [eq_neg_iff_add_eq_zero, ← add_tensor, neg_add_cancel, zero_tensor]

@[simp] theorem tensor_neg (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    f.tensor (-g) = -(f.tensor g) := by
  rw [eq_neg_iff_add_eq_zero, ← tensor_add, neg_add_cancel, tensor_zero]

@[simp] theorem osmul_tensor (a : O X) (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    (a • f).tensor g = a • f.tensor g := by
  apply mat_injective
  simp only [tensor_mat, osmul_mat]
  exact Matrix.smul_kronecker ..

@[simp] theorem tensor_osmul (a : O X) (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    f.tensor (a • g) = a • f.tensor g := by
  apply mat_injective
  simp only [tensor_mat, osmul_mat]
  exact Matrix.kronecker_smul ..

variable {A : Type} [CommRing A] [Over A X]

@[simp] theorem smul_tensor (a : A) (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    (a • f).tensor g = a • f.tensor g :=
  osmul_tensor (algebraMap A (O X) a) f g

@[simp] theorem tensor_smul (a : A) (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') :
    f.tensor (a • g) = a • f.tensor g :=
  tensor_osmul (algebraMap A (O X) a) f g

end Hom

namespace Iso

def tensor (f : E ≃ᵥ E') (g : F ≃ᵥ F') : E.tensor F ≃ᵥ E'.tensor F' where
  hom := f.hom.tensor g.hom
  inv := f.inv.tensor g.inv
  inv_hom := by rw [← Hom.comp_tensor_comp, f.inv_hom, g.inv_hom, Hom.id_tensor_id]
  hom_inv := by rw [← Hom.comp_tensor_comp, f.hom_inv, g.hom_inv, Hom.id_tensor_id]

@[simp] theorem tensor_hom (f : E ≃ᵥ E') (g : F ≃ᵥ F') :
    (f.tensor g).hom = f.hom.tensor g.hom := rfl

@[simp] theorem tensor_inv (f : E ≃ᵥ E') (g : F ≃ᵥ F') :
    (f.tensor g).inv = f.inv.tensor g.inv := rfl

theorem tensor_pull (f : E ≃ᵥ E') (g : F ≃ᵥ F') {Y} (p : AG.Hom Y X) :
    (f.tensor g).pull p = (f.pull p).tensor (g.pull p) := rfl

end Iso

end OAI.NumberTheory.BSD.AG.VB
