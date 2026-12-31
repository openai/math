module

public import OAI.NumberTheory.Langlands.AF.ResolveDefs
public import OAI.NumberTheory.Langlands.Covers.Cover

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {X Y Z : C}

/-- Formal mono in a (not necessarily abelian) additive category. -/
def Mor.IsMono (f : Mor X Y) : Prop :=
  ∀ ⦃Z⦄ ⦃g : Mor Z X⦄, g ≫ₐ f = 0 → g = 0

/-- Formal kernel in an additive category. -/
structure IsKer (f : Mor X Y) (g : Mor Y Z) : Prop where
  mono : f.IsMono
  zero : f ≫ₐ g = 0
  lift : ∀ ⦃W⦄ (p : Mor W Y), p ≫ₐ g = 0 → ∃ s, s ≫ₐ f = p

/-- A criterion for regularity. Covers then coincide with regular epis (cokernels).
The weak base-change axiom for `Covers` suffices since we also have kernels. -/
structure Covers.Regular (S : Covers C) : Prop where
  ker {X Y : C} (f : Mor X Y) : ∃ (K : C) (i : Mor K X), IsKer i f
  factor {X Y : C} (f : Mor X Y) :
    ∃ (Z : C) (p : Mor X Z) (j : Mor Z Y), p ≫ₐ j = f ∧ S.cov p ∧ j.IsMono
  iso {X Y : C} {f : Mor X Y} : S.cov f → f.IsMono → f.IsIso

/-- Existence of the exact completion of a regular additive category. -/
class ExRegAPI : Prop where
  exists_completion {C : Ac.{0}} {S : Covers C} : S.Regular →
    ∃ (D : Ac.{0}) (_ : Abel D) (i : AF C D), i.Resolves ∧
      ∀ {X Y} (f : Mor X Y), (i.map f).Epic ↔ S.cov f

end OAI.NumberTheory.Langlands
