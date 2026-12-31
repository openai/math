module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Ops

/-! # The ideal of a map -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}

/-- The largest quasi-coherent ideal vanishing along `f`. -/
def imIdeal (f : X ⟶ Y) : QIdeal Y :=
  ⨆ (I : QIdeal Y) (_ : I.pull f = ⊥), I

lemma pull_imIdeal (f : X ⟶ Y) : (imIdeal f).pull f = ⊥ := by
  apply bot_unique
  rw [imIdeal, QIdeal.pull_iSup]
  apply iSup_le
  intro I
  rw [QIdeal.pull_iSup]
  exact iSup_le fun h => h.le

lemma le_imIdeal (f : X ⟶ Y) (I : QIdeal Y) : I ≤ imIdeal f ↔ I.pull f = ⊥ :=
  ⟨fun h => bot_unique ((QIdeal.pull_mono f h).trans (pull_imIdeal f).le),
    fun h => le_iSup₂ (f := fun I (_ : I.pull f = ⊥) => I) I h⟩

lemma imIdeal_comp (f : X ⟶ Y) (g : Y ⟶ Z) (I : QIdeal Z) :
    I ≤ imIdeal (f ≫ g) ↔ I.pull g ≤ imIdeal f := by
  rw [le_imIdeal, le_imIdeal]
  rfl

end OAI.NumberTheory.Langlands.AG
