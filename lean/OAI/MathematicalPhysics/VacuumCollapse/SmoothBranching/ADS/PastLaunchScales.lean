module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config

/-!
# Scales for propagation from the cap to launch

The radius called `r_0` in both manuscripts is `r0`; as in the auxiliary
manuscript (propagation to first outgoing pulse), macroscopic time here is
oriented toward the physical past, with origin at the central event.
We take launch intervals centered at macroscopic time `r0`.
The smaller scales are available for widths, including duration.

In our sparse regime `r0`, `r1`, `r2` all lie between `h` and `M`,
with arbitrary power gaps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

variable [Request] [Design] [Moment]

def r0 : ℝ := d ^ (S 500 : ℝ)
def r1 : ℝ := d ^ (S 510 : ℝ)
def r2 : ℝ := d ^ (S 520 : ℝ)

theorem r0_pos : 0 < r0 := Real.rpow_pos_of_pos d_pos _
theorem r1_pos : 0 < r1 := Real.rpow_pos_of_pos d_pos _
theorem r2_pos : 0 < r2 := Real.rpow_pos_of_pos d_pos _

theorem r0_lt_h : r0 < h := scale_lt (by decide) (by decide) (by decide)
theorem r1_lt_r0 : r1 < r0 := scale_lt (by decide) (by decide) (by decide)
theorem r2_lt_r1 : r2 < r1 := scale_lt (by decide) (by decide) (by decide)
theorem M_lt_r2 : M < r2 := scale_lt (by decide) (by decide) (by decide)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
