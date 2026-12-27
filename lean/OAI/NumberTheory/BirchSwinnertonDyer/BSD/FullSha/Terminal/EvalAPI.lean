module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Landing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Eval.Evaluation

/-! # Terminal landing -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal

open P2 H Filter

theorem eventually_landing (K₀ : Level)
    {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection] :
    ∀ᶠ k in huge, ∀ᶠ s in k.life, Landing K₀ T s := by
  exact Eval.landing K₀ T

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal
