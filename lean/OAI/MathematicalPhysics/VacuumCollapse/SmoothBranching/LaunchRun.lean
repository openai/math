module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchData

/-!
# Global launch parameters

`Run` is a common input used in downstream stages of the proof once the data have
been chosen. `Run.r` is the target regularity for passage and `Run.d n` the actual
initial datum (at the `n`th member of the launch sequence), with cosmological constant
`Run.lambda n` (zero in the asymptotically flat construction). The ultimate job will be
to prove that this datum has all the desired properties, for sufficiently large `n`.

Use of an arbitrary sequence of data indexes many eventual assertions and
estimates by a single parameter `n` trending to infinity. Splicing yields *open*
success when we prove eventual success for all sufficiently well-prepared
sequences, via a diagonal contradiction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

class Run where
  r : ℕ
  hr : 100 ≤ r
  d : ℕ → Data
  lambda : ℕ → ℝ

class FlatRun [Run] : Prop where
  zero (n : ℕ) : Run.lambda n = 0

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
