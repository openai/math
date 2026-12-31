module

public import OAI.NumberTheory.Langlands.Price.MassDef

/-!
# Completeness at the triangle level

This is the condition on a price that will be used in the triangulated
arguments. Existence and small errors only are asked for; in enhanced
settings actual limit/colimit universality can then be recovered (this
is the null-cocone argument in P4 phase-measures, windows:limit; such an
enhancement/result is separate from this interface).
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Filter Topology

namespace TriCat

variable (C : TriCat)

/-- A cone of an arrow. -/
noncomputable def coneObj {X Y : C} (f : X ⟶ Y) : C := (C.cone f).choose

theorem coneObj_tri {X Y : C} (f : X ⟶ Y) : ∃ g : Y ⟶ C.coneObj f, C.tri f g :=
  (C.cone f).choose_spec

end TriCat

@[expose] section

namespace Price

variable {C : TriCat.{0}} (P : Price C)

/-- Cost of an arrow. -/
noncomputable def cost {X Y : C} (f : X ⟶ Y) : ℝ := P.mass (C.coneObj f)

/-- Common bounds on phases. -/
def Bounded {ι : Type*} (X : ι → C) : Prop :=
  ∃ a b, ∀ i, P.Ioc a b (X i)

structure DirectSummit (X : ℕ → C) (f : ∀ i, X i ⟶ X (i+1)) : Prop where
  bounded : P.Bounded X
  summable : Summable (fun i => P.cost (f i))

structure InverseSummit (X : ℕ → C) (f : ∀ i, X (i+1) ⟶ X i) : Prop where
  bounded : P.Bounded X
  summable : Summable (fun i => P.cost (f i))

/-- Every summit has an apex approached with vanishing errors. -/
structure Complete : Prop where
  direct ⦃X f⦄ : P.DirectSummit X f →
    ∃ (Y : C) (g : ∀ i, X i ⟶ Y),
      (∀ i, f i ≫ g (i+1) = g i) ∧ Tendsto (fun i => P.cost (g i)) atTop (𝓝 0)
  inverse ⦃X f⦄ : P.InverseSummit X f →
    ∃ (Y : C) (g : ∀ i, Y ⟶ X i),
      (∀ i, g (i+1) ≫ f i = g i) ∧ Tendsto (fun i => P.cost (g i)) atTop (𝓝 0)

end Price

end
end OAI.NumberTheory.Langlands
