module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Transport

/-!
# The point
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace PointVar

variable (X : Type) [Unique X] [TopologicalSpace X] [Plots X]
  {Y : Type} [Var Y]

abbrev data : VarData X where
  model := SFT.base (Sp ℂ)
  points :=
    { toFun := fun _ => (SFT.base (Sp ℂ)).sectionEquiv.symm (𝟙 _)
      invFun := fun _ => default
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  hol_points _ := regAt_const
  hol_points_symm _ := regAt_const

lemma morph (f : Y → X) : letI := (data X).var; Morph f :=
  ⟨(model Y).toBase, funext fun _ => Subsingleton.elim _ _⟩

abbrev qform : letI := (data X).var; QForm X :=
  letI := (data X).var
  ⟨SFT.base (Sp qbar), SFT.Cart.base _⟩

lemma qmorph [QForm Y] (f : Y → X) :
    letI := (data X).var; letI := qform X; QMorph f :=
  ⟨(qmodel Y).toBase, fun _ => Subsingleton.elim _ _⟩

end PointVar

end OAI.AlgebraicGeometry.ZilberPink.AG
