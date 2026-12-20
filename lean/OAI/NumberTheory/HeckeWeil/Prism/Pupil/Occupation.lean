module
public import OAI.NumberTheory.HeckeWeil.Prism.Pupil.Density
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hyperbolic
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Partition function moments and derivatives

Log partition has derivative minus mean, mean has derivative minus variance,
variance has derivative encoding radial density. For unlimited capacity use the
calculations in OAI.NumberTheory.ExtendedRiemannHypothesis BoseMeasure; finite caps by exact subtraction.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil.Prism

namespace Pupil

open Real T

/-- Occupations allowed at capacity `q`. -/
abbrev State (q : ℕ) := {n // Occ q n}

variable {q : ℕ} {x : ℝ}

/-- Identify with `Fin` for finite cap. -/
def finiteStates (hq : 0 < q) : Fin q ≃ State q where
  toFun n := ⟨n, .inr n.isLt⟩
  invFun n := ⟨n, n.property.resolve_left hq.ne'⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Weighted monomial. -/
def term (k : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  n ^ k * exp (-x * n)

/-- Unnormalized moment sum. -/
def moment (q k : ℕ) (x : ℝ) : ℝ :=
  ∑' n : State q, term k x n

theorem exp_lt (hx : 0 < x) : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)

theorem terms (h : 0 < x ∨ 0 < q) (k) : Summable fun n : State q => term k x n := by
  rcases h with hx | hq
  · have := summable_pow_mul_geometric_of_norm_lt_one k
      (show ‖exp (-x)‖ < 1 by rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_lt hx)
    refine (this.subtype _).congr fun n => ?_
    dsimp [term]
    rw [← exp_nat_mul, mul_comm _ (-x)]
  have := Finite.of_equiv _ (finiteStates hq)
  exact summable_of_hasFiniteSupport (Set.toFinite _)

theorem Safe.terms (h : Safe q x) (k) : Summable fun n : State q => term k x n :=
  Pupil.terms (h.imp id And.left) k

theorem term_nonneg (k x n) : 0 ≤ term k x n := by unfold term; positivity

theorem moment_nonneg (q k x) : 0 ≤ moment q k x := tsum_nonneg fun _ => term_nonneg ..

theorem Safe.moment_d (h : Safe q x) (k) :
    HasDerivAt (moment q k) (-moment q (k + 1) x) x := by
  obtain ⟨a, ha, hb⟩ : ∃ a, a < x ∧ (0 < a ∨ 0 < q) := by
    rcases h with hx | ⟨hq, _⟩
    · exact ⟨x / 2, by linarith, Or.inl (by linarith)⟩
    exact ⟨x - 1, by linarith, Or.inr hq⟩
  unfold moment
  rw [← tsum_neg]
  apply hasDerivAt_tsum_of_isPreconnected (Pupil.terms hb (k + 1)) isOpen_Ioi isPreconnected_Ioi
    _ _ (mem_Ioi.mpr ha) (h.terms k) (mem_Ioi.mpr ha)
    (g := fun (n : State q) y => term k y n) (g' := fun (n : State q) y => -term (k + 1) y n)
  · intro n y _
    convert! (((hasDerivAt_id' y).neg.mul_const _).exp.const_mul _) using 1
    dsimp [term]
    ring
  · intro n y (hy : a < y)
    rw [norm_neg, Real.norm_of_nonneg (term_nonneg ..)]
    unfold term
    gcongr

theorem partition_moment (q) : partition q = moment q 0 := by
  ext; simp [partition, moment, term]

theorem occMean_moment (q) : occMean q = fun x => moment q 1 x / moment q 0 x := by
  ext; simp [occMean, partition_moment, moment, term]

theorem Safe.one_le_partition (h : Safe q x) : 1 ≤ partition q x := by
  rw [partition_moment]
  let z : State q := ⟨0, Nat.eq_zero_or_pos q⟩
  simpa [z, term, moment] using (h.terms 0).le_tsum z (fun _ _ => term_nonneg ..)

theorem Safe.partition_pos (h : Safe q x) : 0 < partition q x :=
  one_pos.trans_le h.one_le_partition

theorem Safe.moment_pos (h : Safe q x) : 0 < moment q 0 x := by
  rw [← partition_moment]; exact h.partition_pos

theorem occMean_nonneg (q x) : 0 ≤ occMean q x := by
  rw [occMean_moment]; exact div_nonneg (moment_nonneg ..) (moment_nonneg ..)

theorem occVar_nonneg (q x) : 0 ≤ occVar q x := by
  rw [occVar, partition_moment]
  exact div_nonneg (tsum_nonneg fun _ => by positivity) (moment_nonneg ..)

theorem Safe.occVar_moment (h : Safe q x) :
    occVar q x = moment q 2 x / moment q 0 x - occMean q x ^ 2 := by
  have hs := ((((h.terms 2).hasSum.sub
    ((h.terms 1).hasSum.mul_left (2 * occMean q x))).add
      ((h.terms 0).hasSum.mul_left (occMean q x ^ 2)))).tsum_eq
  have heq (n : State q) : ((n : ℕ) - occMean q x) ^ 2 * exp (-x * n) =
      term 2 x n - 2 * occMean q x * term 1 x n + occMean q x ^ 2 * term 0 x n := by
    unfold term; ring
  rw [occVar, partition_moment, tsum_congr heq, hs]
  change (moment q 2 x - 2 * occMean q x * moment q 1 x + occMean q x ^ 2 * moment q 0 x) / _ = _
  rw [occMean_moment]
  have := h.moment_pos
  field_simp
  ring

theorem Safe.log_d (h : Safe q x) :
    HasDerivAt (fun x => log (partition q x)) (-occMean q x) x := by
  rw [partition_moment, occMean_moment]
  simpa [neg_div] using (h.moment_d 0).log h.moment_pos.ne'

theorem Safe.mean_d (h : Safe q x) :
    HasDerivAt (occMean q) (-occVar q x) x := by
  rw [h.occVar_moment, occMean_moment]
  have := h.moment_pos
  convert! (h.moment_d 1).div (h.moment_d 0) this.ne' using 1
  field_simp
  ring

theorem var_cont (q) : ContinuousOn (occVar q) {x | Safe q x} := by
  have m (k) : ContinuousOn (moment q k) {x | Safe q x} :=
    fun x h => (Safe.moment_d h k).continuousAt.continuousWithinAt
  have b : ContinuousOn (occMean q) {x | Safe q x} :=
    fun x h => (Safe.mean_d h).continuousAt.continuousWithinAt
  exact (((m 2).div (m 0) (fun _ h => (Safe.moment_pos h).ne')).sub (b.pow 2)).congr
    (fun _ h => Safe.occVar_moment h)

theorem partition_full (hx : 0 < x) : partition 0 x = (1 - exp (-x))⁻¹ := by
  refine ((Equiv.subtypeUnivEquiv (fun n => show Occ 0 n from .inl rfl)).tsum_eq
    (fun n => exp (-x * n))).trans ?_
  convert! tsum_geometric_of_lt_one (exp_pos _).le (exp_lt hx) using 2
  ext n; rw [← exp_nat_mul, mul_comm]

theorem partition_sum (hq : 0 < q) (x) :
    partition q x = ∑ n ∈ Finset.range q, exp (-x) ^ n := by
  rw [partition, ← (finiteStates hq).tsum_eq, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun n _ => by rw [← exp_nat_mul, mul_comm]; rfl

theorem partition_zero (hq : 0 < q) : partition q 0 = q := by
  simp [partition_sum hq]

theorem log_split (hq : 0 < q) (hx : 0 < x) :
    log (partition q x) = log (partition 0 x) - log (partition 0 (q * x)) := by
  have hy : 0 < q * x := by positivity
  rw [← log_div (Safe.partition_pos (.inl hx)).ne' (Safe.partition_pos (.inl hy)).ne',
    partition_sum hq, partition_full hx, partition_full hy, inv_div_inv]
  congr 1
  rw [eq_div_iff (sub_pos.mpr (exp_lt hx)).ne', geom_sum_mul_neg, ← exp_nat_mul, mul_neg]

theorem mean_split (hq : 0 < q) (hx : 0 < x) :
    occMean q x = occMean 0 x - q * occMean 0 (q * x) := by
  have hy : 0 < q * x := by positivity
  apply neg_injective
  apply (Safe.log_d (.inl hx)).unique
  refine HasDerivAt.congr_of_eventuallyEq ?_
    ((eventually_gt_nhds hx).mono (fun _ h => log_split hq h))
  convert! (Safe.log_d (.inl hx)).sub
    ((Safe.log_d (.inl hy)).comp x ((hasDerivAt_id' x).const_mul _)) using 1
  ring

theorem var_split (hq : 0 < q) (hx : 0 < x) :
    occVar q x = occVar 0 x - q ^ 2 * occVar 0 (q * x) := by
  have hy : 0 < q * x := by positivity
  apply neg_injective
  apply (Safe.mean_d (.inl hx)).unique
  refine HasDerivAt.congr_of_eventuallyEq ?_
    ((eventually_gt_nhds hx).mono (fun _ h => mean_split hq h))
  convert! (Safe.mean_d (.inl hx)).sub
    (((Safe.mean_d (.inl hy)).comp x ((hasDerivAt_id' x).const_mul _)).const_mul _) using 1
  ring

open OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

theorem log_full (hx : 0 < x) : log (partition 0 x) = potential 1 x := by
  simp [partition_full hx, potential]

theorem mean_full (hx : 0 < x) : occMean 0 x = tail 1 x := by
  have d := (Safe.log_d (q := 0) (.inl hx)).neg
  rw [neg_neg] at d
  exact d.unique ((hasDerivAt_neg_potential one_pos hx).congr_of_eventuallyEq
    ((eventually_gt_nhds hx).mono (fun _ h => congrArg Neg.neg (log_full h))))

theorem var_full (hx : 0 < x) : occVar 0 x = axis 1 x := by
  have d := (Safe.mean_d (q := 0) (.inl hx)).neg
  rw [neg_neg] at d
  exact d.unique ((hasDerivAt_neg_tail one_pos hx).congr_of_eventuallyEq
    ((eventually_gt_nhds hx).mono (fun _ h => congrArg Neg.neg (mean_full h))))

theorem var_d_full (hx : 0 < x) :
    HasDerivAt (occVar 0) (-(2 * π * x * fullBeta x)) x := by
  have d := (hasDerivAt_neg_axis one_pos hx).fun_neg
  simpa [OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.kernel, fullBeta] using d.congr_of_eventuallyEq
    (show occVar 0 =ᶠ[𝓝 x] (fun y => - - axis 1 y) from
      (eventually_gt_nhds hx).mono (fun y h => by simp [var_full h]))

/-- Derivative of variance. -/
theorem var_d (q) (hx : 0 < x) :
    HasDerivAt (occVar q) (-(2 * π * x * beta q x)) x := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [beta_unlimited]; exact var_d_full hx
  have hy : 0 < q * x := by positivity
  refine HasDerivAt.congr_of_eventuallyEq ?_
    ((eventually_gt_nhds hx).mono (fun _ h => var_split hq h))
  convert! (var_d_full hx).sub
    (((var_d_full hy).comp x ((hasDerivAt_id' x).const_mul _)).const_mul _) using 1
  unfold beta
  ring

theorem log_top (q) : Tendsto (fun x => log (partition q x)) atTop (𝓝 0) := by
  have h : Tendsto (fun x => log (partition 0 x)) atTop (𝓝 0) :=
    (tendsto_potential one_pos).congr'
      ((eventually_gt_atTop 0).mono (fun _ hx => (log_full hx).symm))
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact h
  refine Tendsto.congr' ((eventually_gt_atTop 0).mono (fun _ hx => (log_split hq hx).symm)) ?_
  have t := h.comp (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < q))
  simpa using h.sub t

theorem mean_top (q) : Tendsto (occMean q) atTop (𝓝 0) := by
  have h : Tendsto (occMean 0) atTop (𝓝 0) :=
    (tendsto_tail one_pos).congr'
      ((eventually_gt_atTop 0).mono (fun _ hx => (mean_full hx).symm))
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact h
  refine Tendsto.congr' ((eventually_gt_atTop 0).mono (fun _ hx => (mean_split hq hx).symm)) ?_
  have t := h.comp (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < q))
  simpa using h.sub (t.const_mul ((q : ℝ)))

theorem var_top (q) : Tendsto (occVar q) atTop (𝓝 0) := by
  have h : Tendsto (occVar 0) atTop (𝓝 0) :=
    (tendsto_axis one_pos).congr'
      ((eventually_gt_atTop 0).mono (fun _ hx => (var_full hx).symm))
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact h
  refine Tendsto.congr' ((eventually_gt_atTop 0).mono (fun _ hx => (var_split hq hx).symm)) ?_
  have t := h.comp (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < q))
  simpa using h.sub (t.const_mul ((q : ℝ) ^ 2))

end Pupil
end OAI.NumberTheory.HeckeWeil.Prism
