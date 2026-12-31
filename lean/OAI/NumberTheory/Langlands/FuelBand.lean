module

public import OAI.NumberTheory.Langlands.Paid
public import OAI.NumberTheory.Langlands.Charges
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral

/-!
# The band estimate

Upon adding charges of total weight N, energy outside the band [0,N]
is controlled by the original energy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {p : L → Prop} {d : L → ℝ} (J : CutTilt L)

theorem IsRaw.tilt (h : IsRaw p d) : IsRaw p (d + J.bonus) :=
  h.of_le (by simp [h.zero]) (r := J.bonus ⊤)
    (fun x _ => add_le_add le_rfl (J.bonus_mono le_top))

namespace Paid

private theorem tail (h : Paid p d) (t) :
    fuelKernel p (d+J.bonus) t ≤
      (Ioc 0 J.weightSum).indicator (rawProfit p (d+J.bonus)) t +
      (fuelKernel p d t + fuelKernel p d (t-J.weightSum)) := by
  have g := h.toIsRaw.tilt J
  by_cases ht : 0 < t
  · rw [IsRaw.kernel_pos ht]
    by_cases ht' : t ≤ J.weightSum
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨ht,ht'⟩)]
      exact le_add_of_nonneg_right (add_nonneg (h.kernel_nonneg _) (h.kernel_nonneg _))
    rw [indicator_of_notMem (fun e => ht' e.2),zero_add]
    apply le_add_of_nonneg_of_le (h.kernel_nonneg t)
    rw [IsRaw.kernel_pos (by linarith : 0 < t-J.weightSum)]
    apply g.profit_le
    intro x hx
    rw [Pi.add_apply]
    linarith [h.net_le hx (t-J.weightSum), J.charge_nonneg x, J.charge_eq x]
  rw [indicator_of_notMem (fun e => ht e.1), zero_add]
  apply le_add_of_le_of_nonneg _ (h.kernel_nonneg _)
  rw [fuelKernel, fuelKernel,ite_eq_left (not_lt.mp ht), ite_eq_left (not_lt.mp ht)]
  apply sub_le_iff_le_add.mpr
  apply g.profit_le
  intro x hx
  simp only [Pi.add_apply]
  linarith [h.net_le hx t, J.bonus_mono (show x ≤ ⊤ from le_top)]

private theorem integrable_profit (h : IsRaw p d) (N : ℝ) :
    Integrable ((Ioc 0 N).indicator (rawProfit p d)) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr h.continuous_profit.integrableOn_Ioc

theorem tilt (h : Paid p d) : Paid p (d + J.bonus) := by
  have g := h.toIsRaw.tilt J
  apply g.paid
  refine (Integrable.add (integrable_profit g J.weightSum) (h.integrable.add
    (h.integrable.comp_sub_right J.weightSum))).mono' g.measurable_kernel.aestronglyMeasurable ?_
  exact ae_of_all _ (fun t => by rw [Real.norm_of_nonneg (g.kernel_nonneg _)]; exact tail J h t)

theorem band_upper (h : Paid p d) :
    billRaw p (d+J.bonus) ≤
      2 * (∫ t in Ioc 0 J.weightSum, rawProfit p (d+J.bonus) t) + 2 * billRaw p d := by
  have g := h.tilt J
  have a := integrable_profit g.toIsRaw J.weightSum
  have b := h.integrable
  have c := b.comp_sub_right J.weightSum
  have e := integral_mono g.integrable (a.add (b.add c)) (tail J h)
  rw [integral_add' a (b.add c), integral_add' b c,
    integral_indicator measurableSet_Ioc, integral_sub_right_eq_self] at e
  rw [g.bill, h.bill]
  linarith

theorem band_lower (h : Paid p d) (N : ℝ) :
    2 * (∫ t in Ioc 0 N, rawProfit p d t) ≤ billRaw p d := by
  rw [h.bill, ← integral_indicator measurableSet_Ioc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono (integrable_profit h.toIsRaw _) h.integrable
  intro t
  by_cases ht : t ∈ Ioc 0 N
  · rw [indicator_of_mem ht, IsRaw.kernel_pos ht.1]
  · rw [indicator_of_notMem ht]
    exact h.kernel_nonneg t

theorem tilt_bound (h : Paid p d) :
    billRaw p (d + J.bonus) ≤ 2 * J.weightSum *
      ((billRaw p d + rk (⊤ : L))/2 + J.weightSum*rk (⊤ : L)) + 2*billRaw p d := by
  let N := J.weightSum
  let B := (billRaw p d + rk (⊤ : L))/2 + J.weightSum*rk (⊤ : L)
  have e : (∫ t in Ioc 0 N, rawProfit p (d+J.bonus) t) ≤ ∫ _t in Ioc 0 N, B := by
    have g := h.toIsRaw.tilt J
    apply setIntegral_mono_on g.continuous_profit.integrableOn_Ioc
      continuous_const.integrableOn_Ioc measurableSet_Ioc
    intro t ht
    apply g.profit_le
    intro x hx
    have m := rk_mono (show x ≤ ⊤ from le_top)
    dsimp only [B, Pi.add_apply]
    linarith [h.cash hx zero_le_one, J.charge_nonneg x, J.charge_eq x,
      mul_le_mul_of_nonneg_left m J.weightSum_nonneg, mul_nonneg ht.1.le (rk_nonneg x)]
  replace e : (∫ t in Ioc 0 N, rawProfit p (d+J.bonus) t) ≤ N*B := by
    simpa [setIntegral_const, Real.volume_real_Ioc_of_le J.weightSum_nonneg,N] using e
  apply (h.band_upper J).trans
  change _ ≤ 2*N*B + _
  rw [mul_assoc 2 N]
  exact add_le_add (mul_le_mul_of_nonneg_left e (by norm_num)) le_rfl

end Paid
end OAI.NumberTheory.Langlands
