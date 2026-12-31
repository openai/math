module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.EchoAPI.RampaAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Test
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Capture

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio _root_.Filter

/-- Transferred Blip test ↔ cochain test, with frequency-dependent
comb and integer samples. -/
theorem echoAPI {epochIndex : Unit} [epoch : Epoch epochIndex] [Burst] : EchoAPI := by
  exact
    { heard := fun rate _ _ ok => capture rate ok
      hear := fun h _ _ rated lease _ ok _ hd _ _ _ _ ha hb i =>
        track_test h _ ok (capture rated ok.toOK) rated lease hd ha hb i }

variable [Burst]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {J : Type} [Fintype J] {r : Radar K J} {l : LieQuotient K}

/-- Eventual accuracy and quasi-polynomial span for the
frequency-dependent comb, on each fixed seam. -/
theorem radar_final (rate : Rated r l) {e : Seam K} {c b : ℝ}
    (he : e.Sash (c-0.06) (c+0.06) b) :
    ∃ m : ℕ, ∀ᶠ p in atTop, r.Reads p e (r.comb p e) ∧
      r.span p e ≤ Real.exp ((Real.log p)^m) := by
  exact calibrate rate he

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
