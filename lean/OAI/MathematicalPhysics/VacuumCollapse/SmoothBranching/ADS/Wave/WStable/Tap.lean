module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Socket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseState
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.MetricAPI

/-!
# The optical socket: linearity

Here we record the simple link between actual vacuum
coefficients and the fields used in optics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ward

variable {x y z : GravOsc}

theorem state_both (hx : Grav.State x) : (both x).State := ⟨hx, by simpa [both]⟩

theorem both_add (x y : GravOsc) : both (x + y) = both x + both y := by
  rw [both, star_add]; rfl

theorem both_smul (a : ℝ) (x : GravOsc) : both (a • x) = (a : ℂ) • both x := by
  rw [Complex.coe_smul, both, star_smul, star_trivial]; rfl

variable [SecMetric]

theorem line1_eq (x : GravOsc) : line1 x = rl1 x := rfl

theorem line2_eq (x : GravOsc) : line2 x = (2 : ℝ)⁻¹ • rl2 x := by
  rw [line2, one_div]; rfl

variable [SecNorm] [MetricTheory]

theorem line1_add (hx : Grav.State x) (hy : Grav.State y) :
    line1 (x + y) = line1 x + line1 y := by
  unfold line1
  rw [both_add, MetricTheory.add1 (state_both hx) (state_both hy)]
  rfl

theorem line1_smul (hx : Grav.State x) (a : ℝ) :
    line1 (a • x) = a • line1 x := by
  unfold line1
  rw [both_smul, MetricTheory.smul1 _ (state_both hx), Complex.coe_smul]
  ext; exact Complex.smul_re ..

theorem line12_swap (hx : Grav.State x) (hy : Grav.State y) :
    line12 x y = line12 y x := by
  unfold line12
  rw [MetricTheory.swap2 (state_both hx) (state_both hy)]

theorem line12_add (hx : Grav.State x) (hy : Grav.State y) (hz : Grav.State z) :
    line12 (x + y) z = line12 x z + line12 y z := by
  unfold line12
  rw [both_add, MetricTheory.add2 (state_both hx) (state_both hy) (state_both hz)]
  rfl

theorem line12_smul (hx : Grav.State x) (hy : Grav.State y) (a : ℝ) :
    line12 (a • x) y = a • line12 x y := by
  unfold line12
  rw [both_smul, MetricTheory.smul2 _ (state_both hx) (state_both hy), Complex.coe_smul]
  ext; exact Complex.smul_re ..

theorem line2_add (hx : Grav.State x) (hy : Grav.State y) :
    line2 (x + y) = line2 x + line12 x y + line2 y := by
  unfold line2
  rw [line12_add hx hy (hx.add hy), line12_swap hx (hx.add hy),
    line12_swap hy (hx.add hy), line12_add hx hy hx, line12_add hx hy hy, line12_swap hy hx,
    add_assoc, ← add_assoc _ _ (line12 y y), ← two_smul ℝ (line12 x y), smul_add,
    smul_add, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul, add_assoc]

theorem line2_smul (hx : Grav.State x) (a : ℝ) :
    line2 (a • x) = a^2 • line2 x := by
  unfold line2
  rw [line12_smul hx (hx.smul_real a), line12_swap hx (hx.smul_real a),
    line12_smul hx hx, smul_smul a a, sq, smul_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
