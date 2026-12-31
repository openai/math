module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusParams
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.PolarVec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Dual frame

In polar coordinates, passing to `(θ, dx, δ)` displays the two-by-two
block `[-P/q,s;s,b*q]` plus `q` times the round metric. Here we record
the inverse change of variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped SmoothBranching.RealArith

lemma ang_dot_δ {z : V 4} (hz : x z < 2) (p u : V 4) : ang z ⬝ᵥ δ p z u = 0 := by
  rw [δ, dotProduct_sub, ang_dot_fderiv hz, dotProduct_smul, ang_dot_v, smul_zero, sub_zero]

/-- Vector given components θ, dx and δ (tangent to sphere). -/
def frameVec (p z : V 4) (t r : ℝ) (w : V 3) : V 4 :=
  dpolar z (A p (x z) / q p z * t + v p z ⬝ᵥ w) r
    (w + (x z ^ 2 / q p z * t) • v p z)

lemma frameVec_time (p z : V 4) (t r : ℝ) (w : V 3) :
    frameVec p z t r w 0 = A p (x z) / q p z * t + v p z ⬝ᵥ w := rfl

variable {z : V 4} {w : V 3} (hz : x z < 2) (hw : ang z ⬝ᵥ w = 0)

include hw in
private lemma frameVec_perp (p : V 4) (a : ℝ) : ang z ⬝ᵥ (w + a • v p z) = 0 := by
  rw [dotProduct_add, hw, dotProduct_smul, ang_dot_v, smul_zero, add_zero]

include hz

lemma A_div_q (p : V 4) :
    A p (x z) / q p z = 1 + x z ^ 2 / q p z * (v p z ⬝ᵥ v p z) := by
  rw [A_eq hz, add_div, div_self (q_pos p z).ne', div_mul_eq_mul_div]

section
include hw

lemma dx_frameVec (p : V 4) (t r : ℝ) : fderiv ℝ x z (frameVec p z t r w) = r :=
  fderiv_x_dpolar hz (frameVec_perp hw ..) _ _

lemma dang_frameVec (p : V 4) (t r : ℝ) :
    fderiv ℝ ang z (frameVec p z t r w) = w + (x z ^ 2 / q p z * t) • v p z :=
  fderiv_ang_dpolar hz (frameVec_perp hw ..) _ _

lemma θ_frameVec (p : V 4) (t r : ℝ) : θ p z (frameVec p z t r w) = t := by
  rw [θ, dang_frameVec hz hw, dotProduct_add, dotProduct_smul, smul_eq_mul,
    frameVec_time, A_div_q hz]
  rarith

lemma δ_frameVec (p : V 4) (t r : ℝ) : δ p z (frameVec p z t r w) = w := by
  rw [δ, dang_frameVec hz hw, θ_frameVec hz hw, add_sub_cancel_right]

end

lemma time_eq_θ_δ (p u : V 4) :
    u 0 = A p (x z) / q p z * θ p z u + v p z ⬝ᵥ δ p z u := by
  rw [δ, dotProduct_sub, dotProduct_smul, smul_eq_mul, A_div_q hz, θ]
  rarith

lemma frameVec_repr (p u : V 4) :
    frameVec p z (θ p z u) (fderiv ℝ x z u) (δ p z u) = u := by
  rw [frameVec, ← time_eq_θ_δ hz, δ, sub_add_cancel, dpolar_repr hz]

omit hz in
lemma frameVec_zero (p z : V 4) : frameVec p z 0 0 0 = 0 := by
  rw [frameVec, mul_zero, dotProduct_zero, add_zero, mul_zero, zero_smul, add_zero,
    dpolar, smul_zero, zero_smul, sub_zero]
  exact tx_zero_zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
