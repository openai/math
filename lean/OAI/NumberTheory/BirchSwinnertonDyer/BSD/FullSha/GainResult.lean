module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Flags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Charge

/-! Cost of switching the branch flags. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 P2.H

theorem gain_ok (A : Arith) [Shifts A] (k : Knob) :
    ∀ᶠ s in k.life, s.GainOK A := by
  exact gain_ok_impl A k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
