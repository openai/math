module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Word
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Assemble

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope

/-- Slope lemma for ordered configurations modulo linear symmetry. -/
theorem slope {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A : Submodule F V) (k : ℕ) (hk : k < 2 * (Module.finrank F V - Module.finrank F A))
    (f : List V → ℚ)
    (hi : ∀ (e : V ≃ₗ[F] V), (∀ x ∈ A, e x = x) → ∀ w : List V, (∀ x ∈ w, x ∉ A) →
      f (w.map e) = f w)
    (hd : ∀ w : List V, (∀ x ∈ w, x ∉ A) → w.length = k+1 → δ f w = 0) :
    ∃ g : List V → ℚ,
      (∀ (e : V ≃ₗ[F] V), (∀ x ∈ A, e x = x) → ∀ w : List V, g (w.map e) = g w) ∧
      ∀ w : List V, (∀ x ∈ w, x ∉ A) → w.length = k → δ g w = f w := by
  exact slope_impl A k hk f hi hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope
