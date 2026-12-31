module

public import OAI.NumberTheory.Langlands.AG.BK

/-! # Functoriality of bundle K-group -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.BK

variable {k : Type} [CommRing k] {X Y Z : Space k}

lemma pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : BK Z) :
    pull (f ≫ g) x = pull f (pull g x) := by
  suffices pull (f ≫ g) = (pull f).comp (pull g) by rw [this]; rfl
  exact ext fun M => by rw [AddMonoidHom.comp_apply,pull_cl,pull_cl,pull_cl]; rfl

@[simp] lemma pull_id (x : BK X) : pull (𝟙 X) x = x := by
  suffices pull (𝟙 X) = AddMonoidHom.id _ by rw [this]; rfl
  exact ext fun M => by rw [pull_cl]; rfl

end OAI.NumberTheory.Langlands.AG.BK
