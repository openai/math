module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.PhaseDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.ReadHull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Model

/-!
# Elliptic seed theorem

For all sufficiently large `k`, a bounded complex query on a finite nonempty
label set admits a point of the reading hull of length at most `log k`. Its
phase-test cost is bounded in terms of the query bound alone.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell

/-- Elliptic seed passing the given phase test. -/
theorem seed (B : ℝ) :
    ∃ C > 0, ∃ k₀, ∀ S : World, k₀ ≤ S.k →
    ∀ (X : Type) [Finite X] [Nonempty X] (q : X → ℂ), (∀ x, ‖q x‖ ≤ B) →
      ∃ u ∈ S.readHull X, u.len ≤ Real.log S.k ∧ u.test q ≤ C := by
  exact seed_impl B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
