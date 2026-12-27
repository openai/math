module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est.DirectProof


set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open scoped Abelian
open Sums Filter
open scoped ContDiff

variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ]
  [Field E] [NumberField E] {T : Template ℓ Γ E}

theorem Run.growth_d (r : Run (standard ℚ) T) : Growth r.d T.weight := by
  exact Est.growth_d r

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]

theorem Run.mild (r : Run (standard ℚ) T) : Mild r.d T.weight := by
  exact Est.mild r

/-- Uniform variant, eventually for runs omitting primes of total log
cost at most a small power of X. -/
theorem Template.uniform (T : Template ℓ Γ E)
    (K : Set ℝ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ X : ℝ in atTop, ∀ r : Run (standard ℚ) T, r.cost ≤ X ^ δ →
      ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → Function.support ψ ⊆ K →
      ∀ R : ℝ, 0 ≤ R → (∀ j ≤ k, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ R) →
        ‖test r.d X ψ‖ ≤ X ^ (T.weight - 1/2 + ε) * R := by
  exact Est.uniform T K hK ε hε

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
