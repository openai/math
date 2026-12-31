module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Coords
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Derivatives of the radial transitions
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
public section
noncomputable section

open scoped ContDiff

variable {w : ℝ} {n : ℕ∞ω}

lemma gap_ne (h : w < 1 / 2) : 1 - 2 * w ≠ 0 := by linarith only [h]

lemma half_gap (w : ℝ) : (1 / 2 - w)⁻¹ = 2 / (1 - 2 * w) := by
  rw [show 1 / 2 - w = (1 - 2 * w) / 2 by ring, inv_div]

lemma cd_delay (hw : w ≠ 0) (h : 1 - 2 * w ≠ 0) : ContDiffAt ℝ n delay w :=
  (contDiffAt_const.div contDiffAt_id hw).add (contDiffAt_const.mul
    (((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).div
      contDiffAt_id hw).log (div_ne_zero h hw)))

lemma deriv_delay (hw : w ≠ 0) (h : 1 - 2 * w ≠ 0) :
    HasDerivAt delay (-((1 / 2 - w)⁻¹ * w⁻¹ ^ 2)) w := by
  have dw := hasDerivAt_id' w
  have dg := (((dw.const_mul 2).const_sub 1).div dw hw).log (div_ne_zero h hw)
  convert! ((hasDerivAt_const w 2).div dw hw).add (dg.const_mul 4) using 1
  simp only [Pi.div_apply, half_gap]
  field_simp
  ring

lemma cd_turn (h : 1 - 2 * w ≠ 0) : ContDiffAt ℝ n turn w :=
  (contDiffAt_const.mul contDiffAt_id).add
    ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).log h)

lemma deriv_turn (h : 1 - 2 * w ≠ 0) :
    HasDerivAt turn (-2 * w * (1 / 2 - w)⁻¹) w := by
  have dw := (hasDerivAt_id' w).const_mul 2
  convert! dw.add ((dw.const_sub 1).log h) using 1
  rw [half_gap]
  linear_combination 2 * (div_self h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
