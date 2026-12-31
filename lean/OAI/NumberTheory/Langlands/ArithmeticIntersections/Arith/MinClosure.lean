module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveMinimize.MinAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MinBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCostAct
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Prox
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.Degree.Prox
import OAI.NumberTheory.Langlands.Degree.LovaszUSC
import OAI.NumberTheory.Langlands.LMS.JClosure

/-!
# Proof of the arithmetic minimization API
-/

open Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Geometry.Langlands

variable {R : Arith} [Ambient R]

omit [Ambient R] in
private theorem hn {R : Arith} [Coherent R] {A : R.Bundle} (h : A.BoundedSlopes) :
    A.hn.L2 := ((A.boundedSlopes_iff_bounded).mp h).l2

private theorem proj {A B : R.Bundle} (ha : A.BoundedSlopes) (hb : B.BoundedSlopes)
    (x y : Score2 (A.tensor B).Cut) (hp : IsGeoProj (tensorScores A B) x y) :
    (A.tensor B).degree.cost y ≤ (A.tensor B).degree.cost x := by
  let D := (A.tensor B).degree
  have h : D.hn.L2 := A.hn_l2_tensor B (hn ha) (hn hb)
  apply le_of_tendsto (D.tendsto_proxDrop h y)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  let z := D.proxAt t y
  have hz : z ∈ tensorScores A B := by
    obtain ⟨a, b, e⟩ := hp.mem
    unfold z
    rw [← e]
    exact ⟨_, _, (A.proxAt_tensor B (hn ha) (hn hb) ht a b).symm⟩
  have hd : dist y x ^ 2 ≤ dist z x ^ 2 := by
    rw [dist_comm y x, dist_comm z x]
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hp.obtuse z hz)
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) ((D.isProxSupport h ht y).le x)
  change proxDrop t y z ≤ (pairing y x - pairing z x) / t
  rw [proxDrop, div_mul_eq_div_div, pairing, pairing]
  exact div_le_div_of_nonneg_right (by linarith) ht.le

public theorem minBridge : MinBridge R where
  projects := proj
  act := fun _ _ e x => R.rowCost_act e x
  convex ha := Degree.convex_cost _ (hn ha)
  supermod {A} ha := by
    simp only [Degree.cost, neg_neg]
    exact (A.degree.flagDegree (hn ha)).supermod
  lsc {A} ha := by
    have hc : Continuous (fun x : EReal => ↑(A.dim⁻¹) * x) :=
      continuous_iff_continuousAt.mpr fun _ => EReal.Tendsto.const_mul tendsto_id
        (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))
    exact hc.comp_lowerSemicontinuous
      ((A.bdl.degree.lowerSemicontinuous_cost (hn ha.boundedSlopes)).comp A.continuous_toScore)
      (fun _ _ h => mul_le_mul_of_nonneg_left h
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr A.dim_pos.le)))
  mul {A B} ha hb x y := by
    unfold rowCost
    erw [Row.toScore_mul, A.bdl.cost_tensor B.bdl (hn ha.boundedSlopes) (hn hb.boundedSlopes),
      ha.deg, hb.deg, zero_mul, zero_mul, add_zero, EReal.coe_zero, sub_zero,
      EReal.left_distrib_of_nonneg_of_ne_top
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr (A * B).dim_pos.le)) (EReal.coe_ne_top _),
      Row.dim_mul, ← mul_assoc, ← EReal.coe_mul, ← mul_assoc, ← EReal.coe_mul]
    have h₁ : (A.dim * B.dim)⁻¹ * B.dim = A.dim⁻¹ := by field_simp [B.dim_ne_zero]
    have h₂ : (A.dim * B.dim)⁻¹ * A.dim = B.dim⁻¹ := by field_simp [A.dim_ne_zero]
    rw [show A.bdl.rank = A.dim from rfl, show B.bdl.rank = B.dim from rfl, h₁, h₂]

public theorem haveMinimize : HaveMinimize where
  strong _ {_} _ ha {_} p hp := by
    let := LMS.jTheory.{0}
    exact MinBridge.strong (fun i => (p i).canSpec) hp minBridge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
