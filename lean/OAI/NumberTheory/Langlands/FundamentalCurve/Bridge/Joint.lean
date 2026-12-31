module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Restrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense

/-! Comparing setups via common enlargement of sites. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bridge
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift

variable {k : Type} [Field k] {C D E : Display k}
  {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
  {Q : Type} [AddCommGroup Q] [Module ℝ Q] [Lattice Q]

structure Leg (L : DisplayMap D C) (U : Setup D P) (W : Setup C Q)
    (φ : P ≃ₗ[ℝ] Q) : Prop where
  dense : IsDense L
  family : W.family.restrict L = U.family
  across : U.ord.Comparable (W.ord.restrict L) (.id D) φ.toLinearMap
  back : (W.ord.restrict L).Comparable U.ord (.id D) φ.symm.toLinearMap

structure Joint (L : DisplayMap D C) (R : DisplayMap E C)
    (U : Setup D P) (V : Setup E Q) (W : Setup C Q)
    (φ : P ≃ₗ[ℝ] Q) : Prop where
  good : W.Good
  left : Leg L U W φ
  right : Leg R V W (.refl _ _)
  surj (X : C.Test) : X ∈ Set.range L.obj ∨ X ∈ Set.range R.obj

def Moves (L : DisplayMap D C) (R : DisplayMap E C)
    (s : DisplayMap D D) (t : DisplayMap E E) : Prop :=
  ∃ m, (∀ X, L.data (s.obj X) = (m : DisplayMap C C).data (L.obj X)) ∧
    ∀ X, R.data (t.obj X) = m.data (R.obj X)
