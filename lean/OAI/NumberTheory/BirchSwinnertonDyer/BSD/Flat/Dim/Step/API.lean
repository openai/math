module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Expander.Amplify

/-! Existence of expanders, relative to allowed metrics. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

/-- Fixed degree and unbounded (power of 2) sizes. Directed arcs suffice;
the expression works directly with the given permutations. -/
public theorem Step.expansions {k : ℕ} (h : Step k) :
    ∃ (K : ℝ) (c : ℕ), 0 < K ∧ 0 < c ∧
      ∀ n : ℕ, ∃ m ≥ n, ∃ g : Fin c → Equiv.Perm (Fin (2^m)), ∀ d, Allowed d →
        (∑ u, ∑ v, d u v ^ 2) ≤ K * (2:ℝ)^m * ∑ i, ∑ u, d u (g i u) ^ 2 := by
  exact Expander.expansions h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
