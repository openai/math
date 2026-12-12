module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Word

/-!
# Counting sector totals

The number of possible total degrees in a linear bound is subexponential,
by the product structure. Thus the logarithmic overhead of summing
contributions indexed by totals is negligible once normalized by length.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open Filter Real Asymptotics
open scoped Topology

variable {X I : Type*} [DecidableEq X] [DecidableEq I]

private theorem block_count (x : X →₀ ℕ) :
    Tendsto (fun n : ℕ => log (Finset.Iic (n • x)).card / n) atTop (𝓝 0) := by
  have h (i) (hi : i ∈ x.support) :
      Tendsto (fun n : ℕ => log (x i * (n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => x i * (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ <| tendsto_natCast_atTop_atTop.const_mul_atTop
        (by have := Finsupp.mem_support_iff.mp hi; positivity)
    apply IsLittleO.tendsto_div_nhds_zero
    apply (isLittleO_log_id_atTop.comp_tendsto ht).trans_isBigO
    refine ((isBigO_refl _ _).const_mul_left _).add
      (isLittleO_const_left.mpr (.inr ?_)).isBigO
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := tendsto_finsetSum x.support h
  rw [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Finsupp.card_Iic, Finsupp.support_smul_eq hn.ne', Nat.cast_prod]
  simp only [Nat.card_Iic, Finsupp.smul_apply, smul_eq_mul, mul_comm n, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one]
  rw [log_prod (by intros; positivity)]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem count (d : Deg X I) :
    Tendsto (fun n : ℕ => log (Finset.Iic (n • d)).card / n) atTop (𝓝 0) := by
  have h := (block_count d.1).add (block_count d.2)
  rw [add_zero] at h
  refine h.congr (fun n => ?_)
  have e : Finset.Iic (n • d) = Finset.Iic (n • d.1) ×ˢ Finset.Iic (n • d.2) := by
    ext
    simp only [Finset.mem_Iic, Finset.mem_product]
    rfl
  rw [e, Finset.card_product, Nat.cast_mul, log_mul, add_div]
  all_goals
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, Finset.mem_Iic.mpr le_rfl⟩)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
