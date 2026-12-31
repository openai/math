module

public import OAI.NumberTheory.Langlands.Tensor.Price.FlatGap

/-!
# Parallelogram necessity

For a tensor price on real vector space placements with translation-invariant
homogeneous gap, the gap must come from a Euclidean seminorm.

We state this on any real vector space; need only two-dimensional subspaces.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor

def Parallelogram : Prop :=
  ∀ {X K} [AddCommGroup X] [Module ℝ X] [Field K] {p : Price X K} {τ}, p.Law τ →
    τ.side = 0 → p.FlatGap τ →
    ∀ x y, p.gap τ 0 (x + y) ^ 2 + p.gap τ 0 (x - y) ^ 2 =
      2 * p.gap τ 0 x ^ 2 + 2 * p.gap τ 0 y ^ 2

end OAI.NumberTheory.Langlands.Bose
