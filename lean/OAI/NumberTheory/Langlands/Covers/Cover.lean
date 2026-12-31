module

public import OAI.NumberTheory.Langlands.AbelConcrete

/-!
# Realizing covers

A class of covers satisfying Ore-type axioms on an arbitrary additive category.
We give the statement of the existence of a model respecting covers (indeed detecting
all positive primitive inclusions in the coverage).

Applications: points in additive regular categories, Serre quotients.
-/

@[expose] public section

universe u v

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- A saturated class of covers. -/
structure Covers (C : Ac) where
  cov {X Y : C} : Mor X Y → Prop
  id (X) : cov (aid X)
  seq {X Y Z : C} {f : Mor X Y} {g : Mor Y Z} : cov f → cov g → cov (f ≫ₐ g)
  cancel {X Y Z : C} {f : Mor X Y} {g : Mor Y Z} : cov (f ≫ₐ g) → cov g
  base {X Y Z : C} {f : Mor X Y} : cov f → ∀ g : Mor Z Y,
    ∃ (W : C) (e : Mor W Z) (h : Mor W X), cov e ∧ h ≫ₐ f = e ≫ₐ g

namespace Covers

variable {C : Ac.{u}}

/-- `g` locally factors through `f`. -/
def Lifts (S : Covers C) {X Y Z : C} (f : Mor X Y) (g : Mor Z Y) : Prop :=
  ∃ (W : C) (e : Mor W Z) (h : Mor W X), S.cov e ∧ h ≫ₐ f = e ≫ₐ g

/-- A model in which validity of linear lifting rules is exactly local validity. -/
def Realizes (S : Covers C) (M : ModelA.{u,v} C) : Prop :=
  ∀ {X Y Z W : C} (f : Mor X Y) (g : Mor X Z) (h : Mor W Z),
    (∀ x, M.act f x = 0 → ∃ w, M.act h w = M.act g x) ↔
    ∀ (T : C) (p : Mor T X), p ≫ₐ f = 0 → S.Lifts h (p ≫ₐ g)

/-- Existence theorem for models of covers. -/
class Realization : Prop where
  exists_model {C : Ac.{u}} (S : Covers C) : ∃ M : ModelA.{u,u} C, S.Realizes M

theorem exists_model [Realization.{u}] (S : Covers C) : ∃ M : ModelA.{u,u} C, S.Realizes M :=
  Realization.exists_model S

end Covers

end OAI.NumberTheory.Langlands
