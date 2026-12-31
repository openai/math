module

public import OAI.NumberTheory.Langlands.ExplicitData.AnalyticDefs

/-!
# Witness for explicit meromorphic data
-/

@[expose] public section
noncomputable section

open Complex Set Filter
open scoped ComplexConjugate Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

/-- Witness in the meromorphic condition. -/
structure ExplicitData.Witness (D : ExplicitData) (g : ℂ → ℂ) : Prop where
  meromorphic : Meromorphic g
  reflect (z : ℂ) : g (-conj z) = -conj (g z)
  simple (z : ℂ) : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g z
  right : ∀ᶠ z in comap Complex.re atTop, Summable (D.primeExp z) ∧ D.logLaw z = g z

lemma ExplicitData.Witness.isAnalytic {D : ExplicitData} {g : ℂ → ℂ}
    (h : D.Witness g) : D.IsAnalytic :=
  ⟨g, h.meromorphic, h.reflect, h.simple, h.right⟩

lemma ExplicitData.IsAnalytic.witness {D : ExplicitData}
    (h : D.IsAnalytic) : ∃ g, D.Witness g := by
  obtain ⟨g, hm, hr, hs, h⟩ := h
  exact ⟨g, hm, hr, hs, h⟩

end OAI.NumberTheory.Langlands
