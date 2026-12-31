module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.SolveSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAlgebra

/-! # Speed scaling laws -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

public section

lemma turn_speed {d : ℂ} (hd : d ≠ 0) (s : State) (w l : ℝ) :
    (s.turn d).speed w l = s.speed w l := by
  rw [speed, speed, turn_Y hd, turn_Z hd, show wt 3 = 0 from rfl,
    sub_zero, sub_zero, zpow_zero, one_mul, zpow_neg, zpow_one, map_mul,
    Complex.normSq_eq_norm_sq, norm_inv, norm_rot hd, inv_one, one_pow, one_mul]

lemma stretch_speed (r : ℝ) (s : State) (w l : ℝ) :
    (s.stretch r).speed w l = r ^ 2 * s.speed w l := by
  rw [speed, speed, stretch_Y, stretch_Z]
  change _ * (((r : ℂ) ^ (2 : ℤ) * _).re - Complex.normSq ((r : ℂ) ^ (1 : ℤ) * _)) = _
  rw [zpow_one, zpow_ofNat, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    map_mul, Complex.normSq_ofReal]
  ring

lemma zoom_speed {r : ℝ} (hr : r ≠ 0) (s : State) (w l : ℝ) :
    (s.zoom r).speed w l = r ^ 2 * s.speed (r⁻¹ * w) l := by
  rw [speed, speed, zoom_Y hr, zoom_Z hr]
  change _ * (((r : ℂ) ^ (2 : ℤ) * _).re - Complex.normSq ((r : ℂ) ^ (1 : ℤ) * _)) = _
  rw [zpow_one, zpow_ofNat, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    map_mul, Complex.normSq_ofReal]
  ring

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State
