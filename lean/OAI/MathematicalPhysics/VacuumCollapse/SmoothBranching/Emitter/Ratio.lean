module

public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

set_option autoImplicit false

open Filter Topology

/-!
# Ratio limits on a contracting sequence of slabs

We use ratio limits of positive quantities on consecutive seams.
This is convenient both for curvature lower bounds and Jacobi upper bounds.
-/

/-- Eventually positive sequence with a positive ratio limit. -/
structure Ratio (f : ℕ → ℝ) (r : ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < f n
  rate_pos : 0 < r
  tends : Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 r)

namespace Ratio

variable {f g : ℕ → ℝ} {r s : ℝ}

theorem pos_succ (hf : Ratio f r) : ∀ᶠ n in atTop, 0 < f (n + 1) :=
  (tendsto_add_atTop_nat 1).eventually hf.pos

theorem mul (hf : Ratio f r) (hg : Ratio g s) : Ratio (fun n => f n * g n) (r * s) := by
  refine ⟨(hf.pos.and hg.pos).mono fun n h => mul_pos h.1 h.2,
    mul_pos hf.rate_pos hg.rate_pos, ?_⟩
  simp_rw [mul_div_mul_comm]
  exact hf.tends.mul hg.tends

theorem div (hf : Ratio f r) (hg : Ratio g s) : Ratio (fun n => f n / g n) (r / s) := by
  refine ⟨(hf.pos.and hg.pos).mono fun n h => div_pos h.1 h.2,
    div_pos hf.rate_pos hg.rate_pos, ?_⟩
  refine (hf.tends.div hg.tends hg.rate_pos.ne').congr fun n => ?_
  exact div_div_div_comm _ _ _ _

theorem pow (hf : Ratio f r) (k : ℕ) : Ratio (fun n => f n ^ k) (r ^ k) := by
  refine ⟨hf.pos.mono fun n h => pow_pos h k, pow_pos hf.rate_pos k, ?_⟩
  simp_rw [← div_pow]
  exact hf.tends.pow k

theorem geom (hr : 0 < r) : Ratio (fun n => r ^ n) r := by
  refine ⟨Eventually.of_forall (pow_pos hr), hr, ?_⟩
  refine tendsto_const_nhds.congr fun n => ?_
  exact (div_eq_of_eq_mul (pow_pos hr n).ne' (pow_succ' r n)).symm

theorem of_tendsto (hr : 0 < r) (hf : Tendsto f atTop (𝓝 r)) : Ratio f 1 := by
  refine ⟨hf.eventually (lt_mem_nhds hr), zero_lt_one, ?_⟩
  rw [← div_self hr.ne']
  exact (hf.comp (tendsto_add_atTop_nat 1)).div hf hr.ne'

theorem summable (hf : Ratio f r) (hr : r < 1) : Summable f := by
  apply summable_of_ratio_test_tendsto_lt_one hr (hf.pos.mono fun n h => h.ne')
  simpa only [abs_div, Real.norm_eq_abs, abs_of_pos hf.rate_pos] using hf.tends.norm

theorem tendsto_zero (hf : Ratio f r) (hr : r < 1) : Tendsto f atTop (𝓝 0) :=
  (hf.summable hr).tendsto_atTop_zero

theorem inv (hf : Ratio f r) : Ratio (fun n => (f n)⁻¹) r⁻¹ := by
  simpa only [one_div] using (of_tendsto zero_lt_one tendsto_const_nhds).div hf

theorem tendsto_atTop (hf : Ratio f r) (hr : 1 < r) : Tendsto f atTop atTop := by
  have h := tendsto_nhdsWithin_iff.mpr
    ⟨hf.inv.tendsto_zero (inv_lt_one_of_one_lt₀ hr), hf.inv.pos⟩
  exact h.inv_tendsto_nhdsGT_zero.congr fun n => inv_inv _

private theorem eventually_lt (hf : Tendsto f atTop (𝓝 r))
    (h : ∀ᶠ n in atTop, f n < f (n + 1)) :
    ∀ᶠ n in atTop, f n < r := by
  filter_upwards [eventually_forall_ge_atTop.2 h] with n hn
  refine (hn n le_rfl).trans_le (ge_of_tendsto hf ?_)
  filter_upwards [eventually_ge_atTop (n + 1)] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (hn k ((Nat.le_succ n).trans hk)).le

/-- Successive positive increments with ratio tending to `r < 1` imply convergence,
and the remaining distance has the same ratio limit. -/
theorem exists_ratio_of_diff (hf : Ratio (fun n => f (n + 1) - f n) r) (hr : r < 1) :
    ∃ c, Ratio (fun n => c - f n) r := by
  obtain ⟨c, hc⟩ : ∃ c, Tendsto f atTop (𝓝 c) := by
    obtain ⟨l, hl⟩ := hf.summable hr
    refine ⟨l + f 0, ?_⟩
    simpa only [Finset.sum_range_sub, sub_add_cancel]
      using hl.tendsto_sum_nat.add_const (f 0)
  have hp : ∀ᶠ n in atTop, 0 < c - f n := by
    simp_rw [sub_pos]
    exact eventually_lt hc (hf.pos.mono fun n h => sub_pos.mp h)
  have hs : Tendsto (fun n => f (n + 1)) atTop (𝓝 c) :=
    hc.comp (tendsto_add_atTop_nat 1)
  refine ⟨c, hp, hf.rate_pos, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    have h : ∀ᶠ n in atTop, f (n + 1) - a * f n < c - a * c := by
      refine eventually_lt (hs.sub (hc.const_mul a)) ?_
      filter_upwards [hf.tends.eventually (lt_mem_nhds ha), hf.pos] with n hn hpos
      linarith only [(lt_div_iff₀ hpos).mp hn]
    filter_upwards [h, hp] with n hn hpos
    rw [lt_div_iff₀ hpos]
    linarith only [hn]
  · intro a ha
    have h : ∀ᶠ n in atTop, a * f n - f (n + 1) < a * c - c := by
      refine eventually_lt ((hc.const_mul a).sub hs) ?_
      filter_upwards [hf.tends.eventually (gt_mem_nhds ha), hf.pos] with n hn hpos
      linarith only [(div_lt_iff₀ hpos).mp hn]
    filter_upwards [h, hp] with n hn hpos
    rw [div_lt_iff₀ hpos]
    linarith only [hn]

theorem congr (hf : Ratio f r) (h : f =ᶠ[atTop] g) : Ratio g r := by
  refine ⟨?_, hf.rate_pos, hf.tends.congr' ?_⟩
  · filter_upwards [hf.pos, h] with n hn he
    rwa [← he]
  · exact (h.comp_tendsto (tendsto_add_atTop_nat 1)).div h

theorem succ (hf : Ratio f r) : Ratio (fun n => f (n + 1)) r :=
  ⟨hf.pos_succ, hf.rate_pos, hf.tends.comp (tendsto_add_atTop_nat 1)⟩

end Ratio

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter
