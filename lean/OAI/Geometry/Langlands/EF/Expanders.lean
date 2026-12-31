module

public import OAI.Geometry.Langlands.EF.World
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section
namespace OAI.Geometry.Langlands.EF
open scoped BigOperators

/-- Bounded-degree directed permutation expanders, testing squared distances of both
endpoints under the same map. One permutation can be prescribed, e.g. a cycle. -/
def Expanders (W : World) : Prop :=
  ∃ (d : ℕ) (γ : ℝ), 1 ≤ γ ∧ ∀ (n : ℕ) (σ : Equiv.Perm (Fin (2^n))),
    ∃ (π : Fin (2^d) → Equiv.Perm (Fin (2^n))), π 0 = σ ∧
      ∀ (f : Fin (2^n) → Fin (2^n) → ℝ), W.Has f →
        (𝔼 x, 𝔼 y, f x y ^ 2) ≤ γ * 𝔼 i, 𝔼 x, f x (π i x) ^ 2

end OAI.Geometry.Langlands.EF
