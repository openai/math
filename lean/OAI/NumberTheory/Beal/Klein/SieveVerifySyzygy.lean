module

public import OAI.NumberTheory.Beal.Klein.SieveSyzygy

/-! Verification by kernel reduction, task by task. -/

namespace OAI.NumberTheory.Beal.Klein.Sieve.Syzygy

set_option Elab.async false
set_option maxHeartbeats 0

public theorem verified : Run := by
  repeat' apply And.intro
  all_goals
    first
    | apply True.intro
    | decide +kernel

end OAI.NumberTheory.Beal.Klein.Sieve.Syzygy
