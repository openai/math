module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Pulse.Bill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave.Rate

/-!
# Optimizing the test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Filter Real Topology

namespace Pulse

lemma limit_bill (P : Pulse) (k : ℕ) (hk : 3 ≤ k) (T : ℝ) :
    Tendsto (P.bill k T) (𝓝[>] 0) (𝓝 (if k = 3 then P.error else 0)) := by
  exact Wave.limit_bill P k hk T

lemma small (ℓ : ℝ) (pos : 0 < ℓ) : ∃ P : Pulse, 2*P.U < ℓ := by
  exact Wave.narrow ℓ pos

/-- The Riemann pulse. -/
lemma rate : ∃ C : ℝ, ∀ᶠ Y : ℝ in atTop, ∃ P : Pulse,
    2*P.U = log Y ∧ P.error ≤ exp (-2*π*Y + C*log Y) := by
  exact ⟨38, Wave.core⟩

/-- Easier prime bound for a target tolerance. -/
lemma tolerance : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ P : Pulse,
    2*P.U = log (C*(1+log (1/δ))) ∧ P.error ≤ δ := by
  exact Wave.tolerance

end Pulse
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
