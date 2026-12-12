module

public import OAI.NumberTheory.EffectiveVojta.HeightRecipes
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

/-!
# Height predicate for proof search

The predicate uses local maxima of the coordinate lists supplied by
the recipes. The proof search does not need a decision procedure for
this predicate. Number field points give witnesses. Transfer yields a
valuation-theoretic comparison over the field of the model.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta

open OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] [NumberField F]

/-- Height test for one recipe. -/
def Recipe.HeightTest (r : Recipe) (β : F) (xs : List F) (h : ℝ) : Prop :=
  ∃ vs ∈ r.eval β xs, ∃ μ : Place F →₀ ℝ, h = ∑ᶠ v, v.weight * μ v ∧
    ∀ v : Place F,
      (∀ z ∈ vs, z ≠ 0 → Real.log (v.abv z) ≤ μ v) ∧
      ∃ z ∈ vs, z ≠ 0 ∧ Real.log (v.abv z) = μ v

/-- Test for a height code: difference of two projective heights. -/
def HeightReading (c : HeightCode) (β : F) (xs : List F) (h : ℝ) : Prop :=
  ∃ p n, c.1.HeightTest β xs p ∧ c.2.HeightTest β xs n ∧ h = p - n

end OAI.NumberTheory.EffectiveVojta
