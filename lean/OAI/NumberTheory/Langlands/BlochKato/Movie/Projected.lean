module

public import OAI.NumberTheory.Langlands.BlochKato.Theater.Defs
public import OAI.NumberTheory.Langlands.BlochKato.Movie
public import OAI.NumberTheory.Langlands.Permit

/-!
# Theater seam: movie projections
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] {n m : ℕ}

/-- Theater with catalyst capability on the given movie. -/
structure Movie.Projected (B : Movie K n m) (S : Roll K) (R : Theater B.C S)
    (r : ℝ) : Prop extends R.Good B.D r where
  permit : ∃ ρ, ∀ k, (R k).Permit B.enc ρ ∧ (R k).flip.Permit B.enc ρ

end OAI.NumberTheory.Langlands.BlochKato
