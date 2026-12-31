module

public import OAI.NumberTheory.Langlands.AG.EQCPic

/-! # Pullback on rational equivariant Picard -/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.AG
variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y} {u : X ⟶ Y}

namespace EPic

/-- Pullback. -/
def pullQ (f : G.Map H u) :
    (ℚ ⊗[ℤ] EPic H) →ₗ[ℚ] (ℚ ⊗[ℤ] EPic G) :=
  (pull f).toIntLinearMap.baseChange ℚ

lemma pullQ_tmul (f : G.Map H u) (r : ℚ) (x : EPic H) :
    pullQ f (r ⊗ₜ[ℤ] x) = r ⊗ₜ[ℤ] pull f x :=
  LinearMap.baseChange_tmul _ r x

lemma pullQ_comp {Z : Space k} {I : GD Z} (f : G.Map H u) {v : Y ⟶ Z} (g : H.Map I v)
    (x : ℚ ⊗[ℤ] EPic I) :
    pullQ (f.trans g) x = pullQ f (pullQ g x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,h,k]
  | tmul => simp only [pullQ_tmul,pull_comp]

lemma pullQ_id (x : ℚ ⊗[ℤ] EPic G) : pullQ (GD.refl G) x = x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,h,k]
  | tmul => simp only [pullQ_tmul,pull_id]

end EPic
end OAI.NumberTheory.Langlands.AG
