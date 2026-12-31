module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Reel
import OAI.NumberTheory.Langlands.BlochKato.SR.PressThin
import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum.Silence

/-! # Quiet reel selection -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open scoped RealInnerProductSpace
open Filter Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

theorem reels : Reels R := by
  intro k δ T hk hd tiny hT
  have k0 : 0 ≤ k := by linarith
  have c : 0 ≤ 64*k := by positivity
  obtain ⟨K,S⟩ := R.silence c
  refine ⟨T/100, by positivity, fun l _ hl => ?_⟩
  filter_upwards [eventually_ge_atTop 0, tendsto_exp_atTop.eventually
    (eventually_gt_atTop (2*K)), reel_interval R hT.le k0 hl hd tiny] with n hn big reel
  obtain ⟨F,scalar,normF,roll⟩ := reel
  intro y B hB ny
  by_contra! bad
  have lt : 2*K*(exp (-3*n)*B) < exp (-2*n)*B := by
    refine (mul_lt_mul_of_pos_right big (by positivity : 0 < exp (-3*n)*B)).trans_eq ?_
    rw [← mul_assoc, ← exp_add]
    ring_nf
  apply (not_le_of_gt lt)
  apply S.discount (A := n/8) c scalar (-y) (by positivity)
  · exact big.le.trans (exp_le_exp.mpr (by nlinarith))
  · intro t ht
    obtain ⟨A,h⟩ := roll t ht
    have g := bad A
    rw [h, Skate.roll_apply, map_smul, real_inner_smul_left] at g
    rw [inner_neg_right]
    refine le_trans (b := 0) ?_ (by positivity)
    rw [add_comm, ← sub_eq_add_neg, sub_nonpos]
    apply le_of_mul_le_mul_left _ (vol_pos (-t))
    refine le_trans ?_ g.le
    rw [← mul_assoc, vol, ← exp_add]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (by linarith [(abs_le.mp ht).1])) hB.le
  · intro t ht
    refine (real_inner_le_norm ..).trans ?_
    rw [slide_norm, norm_neg]
    refine (mul_le_mul normF ny (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_assoc, ← exp_add, mul_right_comm (exp (-3*n)), ← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) hB.le

end OAI.NumberTheory.Langlands.BlochKato.SR
