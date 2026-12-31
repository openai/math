module

import Mathlib.Topology.Instances.ENNReal.Lemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PathUnit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic

/-!
# Twists by several paths; a closedness property
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {ι : Type*}

lemma Twist.form_sum (S : Finset ι) (d : ι → R.Twist) :
    (∑ i ∈ S, d i).form = ∑ i ∈ S, (d i).form :=
  map_sum (⟨⟨Twist.form, rfl⟩, fun _ _ => rfl⟩ : R.Twist →+ R.UnitForm) d S

section
variable [Finite ι] (v : ι → R.Place)

@[expose] def manyTwist : (ι → ℝ) →+ R.Twist where
  toFun x :=
    { form := manyPath v x
      anti := manyPath v (-x)
      cancel := by rw [← map_add, add_neg_cancel, map_zero] }
  map_add' := fun _ _ => Twist.ext (map_add _ _ _)
  map_zero' := Twist.ext (map_zero _)

lemma manyTwist_form (x) : (manyTwist v x).form = manyPath v x := rfl

lemma manyTwist_mono : Monotone (manyTwist v) := fun _ _ h => manyPath_mono _ h

lemma manyTwist_single [DecidableEq ι] (i : ι) (x : ℝ) :
    manyTwist v (Pi.single i x) = (v i).twist x :=
  Twist.ext (manyPath_single ..)

lemma manyTwist_apply [Fintype ι] (x) : manyTwist v x = ∑ i, (v i).twist (x i) := by
  apply Twist.ext
  rw [manyTwist_form, manyPath_apply, Twist.form_sum]
  rfl

lemma deg_manyTwist [Fintype ι] (x) :
    (manyTwist v x).deg = ∑ i, (v i).weight * x i := by
  simp [manyTwist_apply]

end

namespace Bundle
open Filter
open scoped Topology

variable {A B : R.Bundle} {D : R.Twist}

lemma budget_sum {S : Finset ι} {f : ι → Mor A.gen B.gen}
    (h : ∀ i ∈ S, A.Budget B (f i) D) :
    A.Budget B (∑ i ∈ S, f i) D :=
  Finset.sum_induction _ _ (fun _ _ => Budget.add) budget_bot h

lemma budget_of_eps {f : Mor A.gen B.gen} (c : ℝ)
    (h : ∀ ε > (0 : ℝ), ∃ E, 0 ≤ E ∧ Twist.deg E ≤ ε * c ∧ A.Budget B f (D + E)) :
    A.Budget B f D := by
  rw [budget_form_iff, ← Form.pole_eq_zero]
  have ht : Tendsto (fun ε => ENNReal.ofReal (ε * c * A.rank)) (𝓝[>] 0) (𝓝 0) := by
    have i : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ENNReal.tendsto_ofReal ((i.mul_const c).mul_const A.rank)
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨E,p,k,g⟩ := h ε he
  have le : (A.twist (-E)).form ≤ A.form := by
    rw [Form.le_iff, integral_form, ← budget_zero]
    exact (from_twist ..).mono (neg_nonpos.mpr p)
  refine (Form.pole_le le ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rwa [← budget_form_iff, budget_twist_left, sub_neg_eq_add]
  · rw [deg_form, deg_form, deg_twist, Twist.deg_neg, sub_add_cancel_left, neg_mul, neg_neg]
    exact mul_le_mul_of_nonneg_right k (R.rank_nonneg _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
