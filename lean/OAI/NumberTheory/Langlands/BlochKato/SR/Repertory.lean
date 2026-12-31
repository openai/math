module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Layer

/-!
# Book with provenance predicate
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

/-- A book whose games may be chosen satisfying `On`. -/
def Repertory (A : Device R → Prop) (ρ : ℝ) (On : Game ι → Prop) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ᶠ k : ℕ in atTop,
    ∀ ε : ℝ, 0 < ε → ∃ (δ : ℝ) (g : Game ι),
      0 < δ ∧ δ ≤ ε ∧ g.Campaign A k δ K (ρ - 1/(k:ℝ)) ∧ On g

theorem Repertory.book {A : Device R → Prop} {ρ On} (r : Repertory A ρ On) : Book A ρ := by
  obtain ⟨K,h,a⟩ := r
  refine ⟨K,h,a.mono fun k p ε e => ?_⟩
  obtain ⟨δ,g,v,w,c,_⟩ := p ε e
  exact ⟨δ,g,v,w,c⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
