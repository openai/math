module

public import OAI.NumberTheory.Langlands.DG.ActionLin
public import OAI.NumberTheory.Langlands.DG.CurryNat
public import OAI.NumberTheory.Langlands.DG.Morita

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory
open scoped TensorProduct

variable (A B C : Type) [Category.{0} A] [Category.{0} B] [Category.{0} C]
  [Preadditive A] [Preadditive B] [Preadditive C] [Linear ℚ A] [Linear ℚ B] [Linear ℚ C]

/-- Tensor-product-like functor on linear categories. -/
structure Bilin where
  obj : A → B → C
  hom (a a' b b') : (a ⟶ a') ⊗[ℚ] (b ⟶ b') ≃ₗ[ℚ] (obj a b ⟶ obj a' b')
  id (a b) : hom a a b b (𝟙 a ⊗ₜ 𝟙 b) = 𝟙 _
  comp {a a' a'' b b' b''} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    hom _ _ _ _ ((f ≫ f') ⊗ₜ (g ≫ g')) =
      hom _ _ _ _ (f ⊗ₜ g) ≫ hom _ _ _ _ (f' ⊗ₜ g')

variable {A B C}

namespace Bilin

variable (s : Bilin A B C)

def Covers : Prop := ∀ c, ∃ a b, Nonempty (s.obj a b ≅ c)

@[instance_reducible]
def left (b : B) : A ⥤ C where
  obj a := s.obj a b
  map f := s.hom _ _ _ _ (f ⊗ₜ 𝟙 b)
  map_id a := s.id a b
  map_comp _ _ := by rw [← s.comp,Category.id_comp]

instance (b) : (s.left b).Additive where
  map_add := by simp [left,TensorProduct.add_tmul]

@[instance_reducible]
def right (a : A) : B ⥤ C where
  obj b := s.obj a b
  map g := s.hom _ _ _ _ (𝟙 a ⊗ₜ g)
  map_id b := s.id a b
  map_comp _ _ := by rw [← s.comp,Category.id_comp]

instance (a) : (s.right a).Additive where
  map_add := by simp [right,TensorProduct.tmul_add]

theorem cross {a a' b b'} (f : a ⟶ a') (g : b ⟶ b') :
    (s.left b).map f ≫ (s.right a').map g = s.hom _ _ _ _ (f ⊗ₜ g) := by
  dsimp [left,right]; rw [← s.comp,Category.comp_id,Category.id_comp]

theorem cross' {a a' b b'} (f : a ⟶ a') (g : b ⟶ b') :
    (s.right a).map g ≫ (s.left b').map f = s.hom _ _ _ _ (f ⊗ₜ g) := by
  dsimp [left,right]; rw [← s.comp,Category.comp_id,Category.id_comp]

set_option backward.isDefEq.respectTransparency.types false in
@[instance_reducible]
def action : ActionLin B (lin A) (lin C) where
  obj b := lin.map (s.left b)
  map g := {
    app a := lin.z C ((s.right a).map g)
    nat f := (s.cross f g).trans (s.cross' f g).symm }
  map_id _ a := Subtype.ext ((s.right a).map_id _)
  map_comp _ _ a := Subtype.ext ((s.right a).map_comp _ _)
  map_add _ _ a := Subtype.ext (s.right a).map_add

theorem action_flip (a : A) : s.action.flip a = lin.map (s.right a) :=
  Strict.ext (fun _ => rfl) (fun _ => heq_of_eq rfl)

/-- Shape pairing from a bilinear functor. -/
@[instance_reducible]
def shuffle : ((lin A).bar.tensor (lin B).bar).Hom (lin C).bar :=
  ((uncurry _ _ _).obj s.action.strict.enh).barMap

theorem shuffle_obj (a : A) (b : B) : s.shuffle.obj (a,b) = s.obj a b := rfl

theorem shuffle_inl (b : B) :
    s.shuffle.comp ((lin A).bar.inl (L := (lin B).bar) b) = (lin.map (s.left b)).bar := by
  erw [shuffle,← Shape.Hom.pull_barMap,← Strict.comp_obj,inl_uncurry,
    ← Strict.enh_comp, ← Strict.comp_enh,s.action.vert_comp]
  rfl

theorem shuffle_inr (a : A) :
    s.shuffle.comp ((lin B).bar.inr (K := (lin A).bar) a) = (lin.map (s.right a)).bar := by
  erw [shuffle,← Shape.Hom.pull_barMap,← Strict.comp_obj,inr_uncurry,← s.action_flip]
  rfl

end Bilin

class ShuffleLaw : Prop where
  morita {A B C : Type} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    [Preadditive A] [Preadditive B] [Preadditive C] [Linear ℚ A] [Linear ℚ B] [Linear ℚ C]
    (s : Bilin A B C) : s.Covers → s.shuffle.Morita

end OAI.NumberTheory.Langlands.DG
