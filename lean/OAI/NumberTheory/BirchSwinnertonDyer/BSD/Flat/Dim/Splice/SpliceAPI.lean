module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Splice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Splice.Impl.SpliceImpl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Splice

/-- Catalyst splice for all sufficiently large grid sides ℓ. See `Ready` for the splice specification. -/
public theorem existence {k M C₀ : ℕ} (hk : 0 < k) (hM : 0 < M) (hC : 0 < C₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ H : ℕ, ∀ ℓ ≥ H, ∃ γ : ℝ, 0 ≤ γ ∧ Ready k M C₀ ℓ δ γ := by
  exact Impl.existence hk hM hC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Splice
