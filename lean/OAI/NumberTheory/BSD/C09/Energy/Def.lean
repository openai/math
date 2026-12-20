module

public import OAI.NumberTheory.BSD.C08.Diag.Cost
public import OAI.NumberTheory.BSD.C09.Wave.AsProfile

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cost

/-- The two-sided energy estimate for all finite wave sums and positive effective
widths. The coefficient `a` is fixed and the upper error uses a single constant `K`. -/
def WaveBound {G : PhaseGroup} (C : Cost G) (a : ℕ) (K : ℝ) : Prop :=
  ∀ (P : WaveSum) (t : ℝ), 0 < t →
    a * ‖P.q‖^2 ≤ C.energy (P.profile G) t ∧
    C.energy (P.profile G) t ≤ a * ‖P.q‖^2 + K * P.err^2

end OAI.NumberTheory.BSD.Cost
