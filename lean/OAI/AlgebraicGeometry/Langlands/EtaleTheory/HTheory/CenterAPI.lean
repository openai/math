module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Excision
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.IsCenter.Center

/-! # Diagonal center interface

Geometry needed to give a diagonal blowup using the local center criterion.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space

def DiagonalCenter (K : Type) [Field K] : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃X Y : Over (spec K)⦄ ⦃l r : Y ⟶ X⦄ ⦃i : X ⟶ Y⦄,
    Diagonal d l r i → ∃ I : QIdeal Y.left, I.Defines i.left ∧ IsCenter d Y I

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
