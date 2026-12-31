module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
public import OAI.NumberTheory.Langlands.EN.CostDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.EN.AugCost
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.EN.GoodCost.CostHN
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.ERealIntegral

/-! # Arithmetic height as an admissible bound

Unbounded layer and direct sum formulas. Also a general zero-height test lemma:
the height absorbs the excesses over any zero-height flag. Compare SP (4.10)
and its admissibility criterion via strong convexity. -/

public section

namespace OAI.NumberTheory.Langlands.EN.GoodHeight

variable {V X : Type} [MetricSpace X] [Zero X] [CAT0Cone X] [CompleteSpace X]
  {Y : RefSite V → Type}
  [∀ p, MetricSpace (Y p)] [∀ p, Zero (Y p)] [∀ p, CAT0 (Y p)] [∀ p, CompleteSpace (Y p)]

variable {wt : V → ℝ} {h : X → EReal} {R : ∀ p, SunMap X (Y p)}

/-- One-flag test form of SP (4.10). Combined with tensor additivity for each
binary tensor, of course also implies the finite list formulation. -/
theorem absorption (good : GoodHeight wt h R) (s : Finset V) (x t : X) (ht : h t = 0) :
    ↑(∑ v ∈ s, wt v * ((R (.loc v)).J x (R (.loc v) t) - pairing x t)) ≤ h x := by
  let r v := R (.loc v)
  let f := baseCost wt h r s (fun v => r v t)
  have gf : GoodCost f := good.goodCost_base ..
  let w := ∑ v ∈ s, wt v
  have hw : 0 ≤ w := Finset.sum_nonneg fun _ _ => good.wt_nonneg _
  let J u := ∑ v ∈ s, wt v * (r v).J u (r v t)
  have price : f t = ↑(-(w * dist t 0 ^ 2)) := by
    simp only [f, baseCost, ht, zero_sub, SunMap.J_map_self, ← Finset.sum_mul, EReal.coe_neg, w]
  have bound (u) : J u ≤ w * (dist u 0 * dist t 0) := by
    rw [show w = ∑ v ∈ s, wt v from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left ?_ (good.wt_nonneg _)
    have hh := (r v).abs_J u (r v t)
    rw [(r v).norm] at hh
    exact (le_abs_self _).trans hh
  have opt (u) : obj f (dilate w t) ≤ obj f u := by
    rw [obj, gf.dilate_eq t hw, price, dist_dilate_zero t hw]
    change _ ≤ h u - ↑(J u) + _
    rw [sub_eq_add_neg, add_assoc]
    refine le_trans ?_ (le_add_of_nonneg_left (good.nonneg u))
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [sq_nonneg (dist u 0 - w * dist t 0), bound u]
  have eq := gf.isHN.unique (opt _)
  have low := gf.isHN.support x
  rw [← eq, pairing_dilate_right _ _ hw] at low
  change _ ≤ h x - ↑(J x) at low
  rw [EReal.le_sub_iff_add_le (.inl (by simp)) (.inl (by simp)), ← EReal.coe_add] at low
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rwa [add_comm, ← sub_eq_add_neg] at low

end OAI.NumberTheory.Langlands.EN.GoodHeight

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open _root_.MeasureTheory

variable {R : Arith} [Coherent R] {A B : Row R.B}

theorem rowCost_layers (ha : A.bdl.Neutral) (x : R.generic A) :
    R.rowCost x = eIntegral volume (fun t : ℝ =>
      R.rowCost (A.ofScore (Score2.ind ((A.toScore x).ge t)))) := by
  simp only [R.rowCost_ind]
  let F := (A.toScore x).toScore
  have nd := R.neutral_degree ha
  rw [rowCost, eIntegral_real_mul _ (inv_nonneg.mpr A.dim_pos.le)]
  congr 1
  rw [Degree.cost, Degree.lovasz,
    ← UpperIntegrable.eIntegral_neg (nd.admissible F)]
  congr 1
  ext t
  rw [nd.layer_eq]
  rfl

theorem rowCost_sum_total (ha : A.bdl.Neutral) (hb : B.bdl.Neutral)
    (h : A.Same B) (x : R.generic A) (y : R.generic B) :
    ↑(h.sum.dim) * R.rowCost (R.generic.sum h x y) =
      ↑A.dim * R.rowCost x + ↑B.dim * R.rowCost y := by
  have hs : h.sum.bdl.Neutral := ha.bip hb
  have ax := (R.neutral_degree ha).admissible (A.toScore x)
  have ay := (R.neutral_degree hb).admissible (B.toScore y)
  simp only [dim_mul_rowCost, Degree.cost, Row.toScore_sum]
  rw [← sub_eq_add_neg,
    ← EReal.neg_add (.inr ay.lovasz_ne_top) (.inl ax.lovasz_ne_top)]
  simp only [Degree.lovasz]
  rw [← eIntegral_add ax ay]
  congr 2
  ext t
  rw [(R.neutral_degree ha).layer_eq, (R.neutral_degree hb).layer_eq,
    (R.neutral_degree hs).layer_eq]
  exact Bundle.d_prod A.bdl B.bdl _ _

/-- Thus in particular density on cuts under IsDense. -/
theorem rowCost_ind_finite (U : A.bdl.Cut) :
    R.rowCost (A.ofScore (Score2.ind U)) < ⊤ ↔ A.bdl.Rational U := by
  rw [rowCost_ind, lt_top_iff_ne_top, ← Bundle.d_ne_bot]
  have h := inv_pos.mpr A.dim_pos
  simp [Ne, EReal.mul_eq_bot, h, not_lt.mpr h.le]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

