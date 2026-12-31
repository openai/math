module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun

/-!
# Refrain: a period for echo comparison

Unlike `Stride`, this period is allowed to depend on launch index, and in the
construction we need no upper bound. By multiplying cycles we can always get
a multiple of the stride period, as in `T` below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false

@[expose] public section
noncomputable section

class Refrain where
  reps : ℕ → ℕ
  pos (n : ℕ) : 0 < reps n

namespace Refrain
open SmoothBranching

variable [Refrain] [Stride] [BaseStation]

def T (n : ℕ) : ℝ := reps n * Stride.T

lemma stride_le [BaseOK] (n : ℕ) : Stride.T ≤ T n :=
  le_mul_of_one_le_left Stride.T_pos.le (by exact_mod_cast (pos n))

lemma T_pos [BaseOK] (n : ℕ) : 0 < T n :=
  Stride.T_pos.trans_le (stride_le n)

end Refrain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
