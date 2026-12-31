module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Basic
public import OAI.NumberTheory.Langlands.AG.Subsp.Subspace

/-! # Zero locus of an ideal -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}

namespace QIdeal

def zeros (I : QIdeal X) : Subsp X where
  mem x := I.val x = ⊥
  map φ _ h := by rw [I.naturality, h, Ideal.map_bot]

lemma mem_zeros (I : QIdeal X) (x : X A) : I.zeros.mem x ↔ I.val x = ⊥ := Iff.rfl

lemma zeros_pull (I : QIdeal X) (f : Y ⟶ X) :
    (I.pull f).zeros = I.zeros.preimage f := rfl

lemma pull_zeros (I : QIdeal X) : I.pull I.zeros.ι = ⊥ :=
  ext (fun x => x.2)

lemma zeros_anti : Antitone (zeros (X := X)) :=
  fun _ _ h _ x hx => bot_unique ((h x).trans (le_of_eq hx))

end QIdeal
end OAI.NumberTheory.Langlands.AG
