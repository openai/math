module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings

/-! # Rational notation and subdivision witnesses -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory

abbrev QA (C : Context) := Log.Raw C.R.W.AQ

abbrev payQ (C : Context) : Log.Raw C.R.A ⥤ QA C :=
  Log.Raw.baseChange C.R.W.aAQ

/-- Witness support for a binary subdivision. -/
def BisectOver {R : Type} [Ring R] {A B D : Log.Raw R}
    (f : A ⟶ B) (g : A ⟶ D) (S : Subring R) : Prop :=
  ∃ (l : B ⟶ A) (r : D ⟶ A),
    l.over S ∧ r.over S ∧ l ≫ f = 𝟙 _ ∧ l ≫ g = 0 ∧
    r ≫ f = 0 ∧ r ≫ g = 𝟙 _ ∧ f ≫ l + g ≫ r = 𝟙 _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
