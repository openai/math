module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel.RelNorm

/-! # Transferring scale factors between the two sides of an estimate -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel

set_option autoImplicit false

public section

open SmoothBranching.Ultra

variable {b : Bool} {r t s : Hy ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Hy E}

theorem mul_iff_div (hr : Ev (r ≠ 0)) :
    r * t ≲{b} s ↔ t ≲{b} s/r := by
  constructor
  · intro h
    have h' := Rel.mul_right (Bound.refl r⁻¹) h
    exact Rel.pre (.of_ev_eq (hr.mono fun hr ↦ (inv_mul_cancel_left₀ hr t).symm))
      (h'.trans (.of_ev_eq (.of_forall (div_eq_inv_mul ..).symm)))
  · intro h
    exact (Rel.mul_right (Bound.refl r) h).trans
      (.of_ev_eq (hr.mono fun hr ↦ mul_div_cancel₀ s hr))

theorem smul_iff_div (hr : Ev (r ≠ 0)) :
    ‖r • v‖ ≲{b} s ↔ ‖v‖ ≲{b} s/r := by
  rw [← mul_iff_div hr]
  simp only [_root_.norm_smul, Real.norm_eq_abs]
  exact ⟨Rel.pre ((abs_same r).2.mul .rfl), Rel.pre ((abs_same r).1.mul .rfl)⟩

theorem ratio_smul_iff (hr : Ev (r ≠ 0)) (ht : Ev (t ≠ 0)) :
    ‖(r/t) • v‖ ≲{b} s ↔ ‖v‖ ≲{b} t*s/r := by
  rw [smul_iff_div ((hr.and ht).mono fun h ↦ div_ne_zero h.1 h.2)]
  simp only [div_div_eq_mul_div, mul_comm]

theorem cancel_smul (hr : 1 ≲ r) (h : ‖r • v‖ ≲{b} s) : ‖v‖ ≲{b} s := by
  simp only [_root_.norm_smul, Real.norm_eq_abs] at h
  simpa only [one_mul] using Rel.pre ((hr.trans (abs_same r).2).mul .rfl) h

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel
