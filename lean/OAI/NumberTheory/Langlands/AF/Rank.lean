module

public import OAI.NumberTheory.Langlands.AF.GenerationDef
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Rank-dense PP generation

`F.RankGenerates`: every object in target is a subquotient of some `F X`,
and subobjects of these are approximately definable by PP formulas in
the signature of the source, for the metric induced by the distinguished
real length in target.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

variable {C D : Ac} [Abel D] [Measured D]

/-- Predicate approximable by PP formulas. -/
def Approximable (F : AF C D) {X : C} (S : Sb (F X)) : Prop :=
  ∀ ε > 0, ∃ (Y Z : C) (f : Mor X Z) (g : Mor Y Z),
    (len D).sbDist (F.preRange f g) S < ε

/-- The target is PP-generated modulo rank closure by this additive diagram. -/
structure RankGenerates (F : AF C D) : Prop where
  subquot : F.SubquotDense
  approx {X : C} (S : Sb (F X)) : F.Approximable S

theorem Generates.rankGenerates {F : AF C D} (h : F.Generates) : F.RankGenerates :=
  ⟨h.subquot, by
    intro X S ε hε
    obtain ⟨Y, Z, f, g, e⟩ := h.present S
    exact ⟨Y, Z, f, g, by simpa [e, Length.sbDist]⟩⟩

end OAI.NumberTheory.Langlands.AF
