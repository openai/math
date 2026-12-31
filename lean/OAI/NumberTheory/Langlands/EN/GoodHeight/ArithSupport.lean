module

public import OAI.NumberTheory.Langlands.EN.CostDefs
import OAI.NumberTheory.Langlands.EN.AugCost
import OAI.NumberTheory.Langlands.EN.EShift
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! The support inequality at a reference of height zero. -/

public section

namespace OAI.NumberTheory.Langlands.EN.GoodHeight
variable {V X : Type} [MetricSpace X] [Zero X]
  {Y : RefSite V → Type} [∀ p, MetricSpace (Y p)] [∀ p, Zero (Y p)]
  {wt : V → ℝ} {height : X → EReal} {R : ∀ p, SunMap X (Y p)}
  (h : GoodHeight wt height R) (s : Finset V)
variable [CAT0Cone X] [CompleteSpace X] [∀ p, CAT0 (Y p)] [∀ p, CompleteSpace (Y p)]
include h

theorem support {m : X} (hm : height m = 0) (x : X) :
    ↑(∑ v ∈ s, wt v * ((R (.loc v)).J x (R (.loc v) m) - pairing x m)) ≤ height x := by
  let f := baseCost wt height (fun v => R (.loc v)) s (fun v => R (.loc v) m)
  let w := ∑ v ∈ s, wt v
  have hw : 0 ≤ w := Finset.sum_nonneg fun v _ => h.wt_nonneg v
  have hf : GoodCost f := h.goodCost_base _ _
  -- Minimizer via the sharp norm bound.
  have hh : dilate w m = hn f := by
    have hm' : height (dilate w m) = 0 := by
      rcases hw.eq_or_lt with hw | hw
      · rw [← hw, zero_dilate, h.zero]
      · rw [h.hom m hw, hm, mul_zero]
    apply hf.hn_unique
    intro y
    simp only [f, obj, baseCost, hm', SunMap.J_dilate _ _ _ hw,
      SunMap.J_map_self, dist_dilate_zero m hw, ← Finset.sum_mul]
    rw [sub_coe_add, zero_add, coe_le_add_coe, coe_le_sub_coe]
    apply le_trans _ (h.nonneg y)
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hy : (∑ v ∈ s, wt v * (R (.loc v)).J y (R (.loc v) m)) ≤
        w * (dist y 0 * dist m 0) := by
      unfold w
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (h.wt_nonneg v)
      exact ((le_abs_self _).trans ((R _).abs_J ..)).trans_eq (by rw [SunMap.norm])
    unfold w at hy ⊢
    linarith only [hy, sq_nonneg (dist y 0 - (∑ v ∈ s, wt v) * dist m 0)]
  have k := hf.isHN.support x
  rw [← hh, pairing_dilate_right _ _ hw] at k
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [sub_eq_neg_add]
  exact coe_le_sub_coe.mp k

end OAI.NumberTheory.Langlands.EN.GoodHeight
