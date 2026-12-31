module

public import OAI.NumberTheory.Langlands.AG.QC.TensorFunctor
public import OAI.NumberTheory.Langlands.AG.QC.Linear

/-!
# Linearity of tensor
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

open scoped TensorProduct

variable {k : Type} [CommRing k] {X : Space k} {M M' N N' : QC X}

lemma add_tensorHom (f f' : M ⟶ M') (g : N ⟶ N') :
    tensorHom (f + f') g = tensorHom f g + tensorHom f' g :=
  tensor_hom_ext fun _ _ _ _ => TensorProduct.add_tmul ..

lemma tensorHom_add (f : M ⟶ M') (g g' : N ⟶ N') :
    tensorHom f (g + g') = tensorHom f g + tensorHom f g' :=
  tensor_hom_ext fun _ _ _ _ => TensorProduct.tmul_add ..

@[simp] lemma zero_tensorHom (M M' : QC X) (g : N ⟶ N') :
    tensorHom (0 : M ⟶ M') g = 0 :=
  tensor_hom_ext fun _ _ _ _ => TensorProduct.zero_tmul ..

@[simp] lemma tensorHom_zero (f : M ⟶ M') (N N' : QC X) :
    tensorHom f (0 : N ⟶ N') = 0 :=
  tensor_hom_ext fun _ _ _ _ => TensorProduct.tmul_zero ..

lemma smul_tensorHom (r : k) (f : M ⟶ M') (g : N ⟶ N') :
    tensorHom (r • f) g = r • tensorHom f g :=
  tensor_hom_ext fun A x m n =>
    (TensorProduct.smul_tmul' (algebraMap k A r) (f.app x m) (g.app x n)).symm

lemma tensorHom_smul (f : M ⟶ M') (r : k) (g : N ⟶ N') :
    tensorHom f (r • g) = r • tensorHom f g :=
  tensor_hom_ext fun _ _ _ _ => TensorProduct.tmul_smul ..

instance (N : QC X) : (tensorRight N).Additive where
  map_add := by intro _ _ f g; exact add_tensorHom f g (𝟙 N)

instance (N : QC X) : (tensorRight N).Linear k where
  map_smul := by intro _ _ f r; exact smul_tensorHom r f (𝟙 N)

instance (M : QC X) : (tensorLeft M).Additive where
  map_add := by intro _ _ f g; exact tensorHom_add (𝟙 M) f g

instance (M : QC X) : (tensorLeft M).Linear k where
  map_smul := by intro _ _ f r; exact tensorHom_smul (𝟙 M) r f

instance (f : M ⟶ M') (g : N ⟶ N') [IsIso f] [IsIso g] : IsIso (tensorHom f g) :=
  inferInstanceAs (IsIso (tensorIso (asIso f) (asIso g)).hom)

end QC
end OAI.NumberTheory.Langlands.AG
