module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Loaded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Veil

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 H Filter

/-- Loaded transfers give bands. -/
theorem eventually_bandReady (K₀ : Level)
    {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection] :
    ∀ᶠ k in huge, ∀ᶠ s in k.life, s.BandReady K₀ T := by
  exact band_impl K₀ T

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
