module

public import OAI.NumberTheory.Langlands.Degree.Smooth
public import OAI.NumberTheory.Langlands.CutTilt
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-! Smooth via profit of a single-cut tilt. -/

public section
namespace OAI.NumberTheory.Langlands.Degree

open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable (D : Degree L)

lemma tilt_net_le_iff (b : ℝ≥0) (x y : L) (z : ℝ) :
    (D + CutTilt.degree [(2*b, x)]).net b y ≤ z ↔
    D y ≤ ↑(z - b * rk x + b * rdist x y) := by
  simp only [net, add_apply, CutTilt.degree_apply, CutTilt.bonus_cons,
    CutTilt.bonus_nil, add_zero, NNReal.coe_mul, NNReal.coe_ofNat]
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_add]
  rw [show z - b * rk x + b * rdist x y =
      (z + b * rk y) - 2 * b * rk (y ⊓ x) by simp only [rdist, gap, inf_comm x y]; ring]
  rw [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))]

lemma smooth_eq_profit (b : ℝ≥0) (x : L) :
    D.smooth b x = (D + CutTilt.degree [(2*b, x)]).profit b - b * rk x := by
  apply le_antisymm
  · exact D.smooth_le_iff.mpr fun y ↦ (D.tilt_net_le_iff ..).mp (net_le_profit ..)
  · rw [sub_le_iff_le_add]
    apply profit_le
    intro y
    rw [tilt_net_le_iff, add_sub_cancel_right]
    exact D.le_smooth_add ..

end OAI.NumberTheory.Langlands.Degree
