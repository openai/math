module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.Degree.HN
public import OAI.NumberTheory.Langlands.Degree.Capacity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.Cage

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.CostTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ProfitTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CutBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pre
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
import OAI.NumberTheory.Langlands.Sb.BoxPlusPull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-!
# Escaping a cage

Measure the gap of a high-slope source cut against a boxPlus formed from
the focus-kernel cut and a panel optimizer. The focus-kernel cut is clear
for this degree.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} [Compatible R] {A B : R.Bundle}

private theorem Neutral.isOpt_tLeft (h : A.Neutral)
    {t : ℝ} {d : B.Cut} (hd : B.degree.IsOpt t d) :
    (A.tensor B).degree.IsOpt t ((tLeft A.gen).sub d) := by
  unfold Degree.IsOpt
  refine le_antisymm (Degree.net_le_profit ..) ?_
  rw [h.profit_tensor_left, Degree.net, degree_apply]
  rw [← (EReal.addLECancellable_coe _).add_le_add_iff_right, EReal.sub_add_cancel]
  have k : rk ((tLeft A.gen).sub d) = A.rank * rk d :=
    Sb.rk_tLeft_sub _
  rw [k, ← EReal.coe_add,
    show A.rank * B.degree.profit t + t * (A.rank * rk d) =
      A.rank * (B.degree.profit t + t * rk d) by ring]
  exact le_d_tLeft h hd.degree_eq.ge

private theorem shave {f : Mor A.gen B.gen} (h : A.Integral B f) {t : ℝ} {d : B.Cut}
    (hd : B.degree.IsOpt t d) (p : A.Cut) :
    A.degree.net t p ≤ A.degree.net t (p ⊓ f.pull d) := by
  have k := h.net_exchange t p d
  rw [hd, add_comm (B.degree.net t (f.push p ⊔ d))] at k
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp
    (k.trans (add_le_add_right (Degree.net_le_profit ..) _))

namespace Panel

variable [IsDense R] {y : B.Panel} {k : A.Cut}

omit [Compatible R] in
private theorem cage_proj (hy : y.Bound) (hk : A.Rational k) :
    (y.cage k).bundle.Integral (hk.quotBundle.tensor y.bundle) (k.proj ▷ₐ B.gen) := by
  rw [← integral_form, ← tensor_form, ← form_top (A := hk.quotBundle), ← form,
    ← form, ← form_tensor]
  have m :
      (A.tensor B).map (hk.quotBundle.tensor B) ((A.sat k).proj ▷ₐ B.obj) =
        (k.proj ▷ₐ B.gen) := by
    rw [map_tensor, map_aid, hk.quotBundle_map]
  rw [← m, ← le_pre_iff, ← sb_le_sb, sb_pre, sb_tensor, sb_top, Sb.top_tensor,
    hy.sb_cage hk, Sb.boxPlus_eq_pull]
  exact le_rfl

/-- Escaping under a high-slope condition. -/
theorem cage_net (hA : A.Neutral) (hy : y.Bound) (hk : A.Clear k)
    {t : ℝ} {d : B.Cut} (hd : y.bundle.degree.IsOpt t d)
    (p : (A.tensor B).Cut) :
    (y.cage k).bundle.degree.net t p ≤
      (y.cage k).bundle.degree.net t (p ⊓ k.boxPlus d) := by
  rw [Sb.boxPlus_eq_pull]
  have q := A.neutral_quotBundle_of_clear hA hk.asRat hk
  exact shave (cage_proj hy hk.asRat) (q.isOpt_tLeft hd) p

private theorem panel_reward (hy : y.Bound) (t s : ℝ) (p : B.Cut) :
    y.bundle.degree.net (-t) p =
      B.degree.reward s p + ↑((t-s)*rk p - y.cost p : ℝ) := by
  rw [← Degree.reward_eq_net]
  unfold Degree.reward
  rw [degree_apply, hy.d_bundle, degree_apply]
  change B.d p + -(↑(y.cost p) : EReal) + _ = _
  rw [add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_assoc, ← EReal.coe_add]
  ring_nf

private theorem crossing [FormComplete R] (hy : y.Bound) {t s : ℝ} {p d : B.Cut}
    (hp : B.degree.reward s p ≠ ⊥)
    (lo : B.degree.reward s (p ⊓ d) ≤ B.degree.reward s p)
    (hi : y.bundle.degree.net (-t) p ≤ y.bundle.degree.net (-t) (p ⊓ d)) :
    (t-s)*gap p d ≤ y.cost p := by
  rw [panel_reward hy _ s, panel_reward hy _ s] at hi
  have c : AddLECancellable (B.degree.reward s p) := by
    rw [← EReal.coe_toReal (B.degree.reward_ne_top s p) hp]
    exact EReal.addLECancellable_coe _
  have h := c.add_le_add_iff_left.mp (hi.trans (add_le_add_left lo _))
  rw [EReal.coe_le_coe_iff] at h
  rw [gap]
  linarith only [h, hy.cost_nonneg (p ⊓ d)]

/-- Quantified estimate: `p` is good compared with its intersection
with the boxPlus in the original degree, while `d` wins for the panel. -/
theorem escape [FormComplete R] (hA : A.Neutral) (hy : y.Bound) (hk : A.Clear k)
    {t s : ℝ} {d : B.Cut} (hd : y.bundle.degree.IsOpt (-t) d)
    {p : (A.tensor B).Cut}
    (hp : (A.tensor B).degree.reward s p ≠ ⊥)
    (lo : (A.tensor B).degree.reward s (p ⊓ k.boxPlus d) ≤
      (A.tensor B).degree.reward s p) :
    (t-s) * gap p (k.boxPlus d) ≤ (y.cage k).cost p :=
  crossing (hy.cage k) hp lo (cage_net hA hy hk hd p)

end Panel
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
