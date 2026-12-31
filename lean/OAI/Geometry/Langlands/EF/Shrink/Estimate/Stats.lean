module

public import OAI.Geometry.Langlands.EF.Shrink.Estimate.Warm
public import OAI.Geometry.Langlands.EF.Shrink.Estimate.Box
import OAI.Geometry.Langlands.EF.Shrink.Estimate.Shears
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Consequences of minimizing shear score. -/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Estimate

open Finset

variable {k l d : ℕ} {Z : Type} [Fintype Z]

private def X (w : Raw d k l Z) (j : Tests k l) (z : Z) (i : Fin d) (t : Bits2 l) : ℝ :=
  ∑ c, (w z i c (t + shear k l j c) : ℝ)

private def mean (w : Raw d k l Z) (z : Z) (i : Fin d) : ℝ :=
  (∑ c, ∑ t, (w z i c t : ℝ)) / 2^l

private def varSum (w : Raw d k l Z) (j : Tests k l) : ℝ :=
  ∑ z, ∑ i, ∑ t, (X w j z i t - mean w z i)^2

private theorem bits : Fintype.card (Bits2 l) = 2^l := by simp

omit [Fintype Z] in
private theorem total (w : Raw d k l Z) (j : Tests k l) (z : Z) (i : Fin d) :
    ∑ t, X w j z i t = ∑ c, ∑ t, (w z i c t : ℝ) := by
  unfold X
  rw [sum_comm]
  exact sum_congr rfl fun c _ => Equiv.sum_comp (Equiv.addRight (shear k l j c))
    (fun t => (w z i c t : ℝ))

private theorem min_var {w : Raw d k l Z} {j : Tests k l}
    (hj : ∀ j', shearScore w j ≤ shearScore w j') :
    varSum w j ≤ 2 * (∑ z, ∑ i, ∑ c, ∑ t, (w z i c t : ℝ)^2) := by
  have hmin (j') : varSum w j ≤ varSum w j' := by
    have h : ∑ z, ∑ i, ∑ t, X w j z i t ^ 2 ≤
        ∑ z, ∑ i, ∑ t, X w j' z i t ^ 2 := by
      unfold X
      have e := Nat.cast_le (α := ℝ) |>.mpr (hj j')
      simpa [shearScore] using e
    unfold varSum
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, total]
    exact add_le_add (sub_le_sub h le_rfl) le_rfl
  have hk : 0 < (Fintype.card (Tests k l) : ℝ) := by rw [Fintype.card_fin]; positivity
  apply le_of_mul_le_mul_left _ hk
  calc
    _ = ∑ _ : Tests k l, varSum w j := by simp
    _ ≤ ∑ j', varSum w j' := sum_le_sum fun _ _ => hmin _
    _ ≤ _ := by
      unfold varSum
      rw [sum_comm, mul_sum, mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [sum_comm, mul_sum, mul_sum]
      exact sum_le_sum fun i _ => shear_spec k l (fun c t => (w z i c t : ℝ))

variable {V : Type} [Fintype V] {h : ℝ} {mark : V → Bool} {x : V → Fin d → Bits2 k → ℕ}

/-- Marked vertices carry enough width. -/
public theorem Warm.marked (hw : Warm h mark x) :
    (#{v | mark v = true} : ℝ) * (h * 2^k) ≤
      ∑ v, ∑ i, ∑ c, (x v i c : ℝ) := by
  obtain ⟨l, Z, _, e, w, j, _, hx, hm⟩ := hw
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  conv_lhs => rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  conv_rhs => rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : heavy h w z
  · simp_rw [ite_eq_left ((hm z _).mpr hz)]
    rw [sum_const, card_univ, bits, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_comm, sum_comm]
    simp_rw [hx]
    change _ ≤ ∑ i, ∑ t, X w j z i t
    simp_rw [total]
    obtain ⟨i, hi⟩ := hz
    push_cast at hi
    exact hi.trans (single_le_sum (f := fun i => ∑ c, ∑ t, (w z i c t : ℝ))
      (fun _ _ => by positivity) (mem_univ i))
  · simp_rw [ite_eq_right ((hm z _).not.mpr hz)]
    rw [sum_const_zero]
    positivity

omit [Fintype Z] in
private theorem cell {w : Raw d k l Z} {z : Z} (hz : ¬heavy h w z)
    {T : ℝ} (ht : 2 * (h * 2^k)^2 ≤ T) (i : Fin d) (y : ℝ) :
    excess T (y^2) ≤ 2 * (y - mean w z i)^2 := by
  have hm : mean w z i ≤ h * 2^k := by
    unfold heavy at hz
    push Not at hz
    have e := hz i
    push_cast at e
    exact (div_le_iff₀ (by positivity)).mpr e.le
  have := pow_le_pow_left₀ (by unfold mean; positivity) hm 2
  exact excess_le_iff.mpr ⟨by linarith [sq_nonneg (y - 2 * mean w z i)], by positivity⟩

/-- At unmarked vertices, little spill in copy-sums. -/
public theorem Warm.spill (hw : Warm h mark x) {T : ℝ} (ht : 2 * (h * 2^k)^2 ≤ T) :
    (∑ v, ∑ i, if mark v then 0 else excess T ((∑ c, (x v i c : ℝ))^2)) ≤
      4 * ∑ v, ∑ i, ∑ c, (x v i c : ℝ)^2 := by
  obtain ⟨l, Z, _, e, w, j, hj, hx, hm⟩ := hw
  calc
    _ ≤ 2 * varSum w j := by
      unfold varSum
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun t _ => ?_
      split
      · positivity
      · rename_i hneg
        simp_rw [hx]
        exact cell ((hm z t).not.mp hneg) ht i (X w j z i t)
    _ ≤ 4 * ∑ z, ∑ i, ∑ c, ∑ t, (w z i c t : ℝ)^2 := by
      rw [show (4:ℝ) = 2*2 by norm_num, mul_assoc]
      exact mul_le_mul_of_nonneg_left (min_var hj) (by norm_num)
    _ = _ := by
      symm
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine congrArg _ (sum_congr rfl fun z _ => ?_)
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp_rw [hx]
      exact sum_congr rfl fun c _ => Equiv.sum_comp (Equiv.addRight (shear k l j c))
        (fun t => (w z i c t : ℝ)^2)

end OAI.Geometry.Langlands.EF.Shrink.Estimate
