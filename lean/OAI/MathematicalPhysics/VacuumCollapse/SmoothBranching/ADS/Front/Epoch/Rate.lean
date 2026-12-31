module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Cost in a hot window

At near-maximal effective strength of the nonlinearity ("hot"), we need
the full leading wave and its concentration structure. See ADS Y.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Micro

variable [Request] [Design]

section
variable [Moment] [Tempo] [Horizon]

/-- Size with a little room. Used as the normalizing amplitude in
critical estimates. -/
def allowance (t : ℝ) : ℝ :=
  amp t * N ^ (100 * eta)

theorem allowance_pos (t : ℝ) : 0 < allowance t :=
  mul_pos (amp_pos t) (Real.rpow_pos_of_pos N_pos _)

end

/-- Critical/high regime. -/
def Hot [Scene] [Pace] [Span] (i : HPane) : Prop :=
  Ev (N ^ (-10 * eps) ≤ P (mark i) * amp (mark i))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch
