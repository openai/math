module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Comparison

/-!
# Log approximation on compact subsets

In addition to PointApprox for the whole spectrum in bits,
any compact subset and logs in nats.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

/-- Uniform density on any compact subset. -/
def CompactApprox : Prop :=
  ∀ {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (s : Set (Point K S)), IsCompact s →
    ∀ (f : s → ℝ), Continuous f → ∀ ε : ℝ, 0 < ε →
      ∃ (x y : Obj K S) (m : ℕ), x ≠ 0 ∧ y ≠ 0 ∧ 0 < m ∧
        ∀ φ : s, |(Real.log (φ.val x) - Real.log (φ.val y)) / m - f φ| ≤ ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
