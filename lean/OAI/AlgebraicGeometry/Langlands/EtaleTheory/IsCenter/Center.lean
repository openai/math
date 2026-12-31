module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
public import OAI.NumberTheory.Langlands.AG.QIdeal.Span
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic

/-! # Smooth blowup centers -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

variable {K : Type} [Field K]

/-- Local form for a smooth blowup center of codimension `d` in a variety. -/
structure IsCenter (d : ℕ) (X : Over (spec K)) (I : QIdeal X.left) : Prop where
  pos : 0 < d
  chart (p : X.left.Pt) (hp : p ∈ I.vanishing) :
    ∃ (U : Space ℤ) (i : U ⟶ X.left) (x : Fin d → (QC.unit U).Sec),
      OpenImm i ∧ p ∈ Set.range (ptMap i) ∧
      I.pull i = QIdeal.span x ∧ Smooth (AffSpace.lift (i ≫ X.hom) x)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
