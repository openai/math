module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Chart
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.PSeries

/-! Zeros of bounded analytic functions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open Real Metric MeromorphicOn
open scoped Topology


variable {f : ℂ → ℂ} {r M : ℝ}

private lemma divpos {z : ℂ} (hz : z ∈ closedBall (0:ℂ) |r|)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 |r|)) (h₀ : f 0 ≠ 0) (hn : f z = 0) :
    1 ≤ divisor f (closedBall 0 |r|) z := by
  have hpos : analyticOrderAt f z ≠ 0 := by simpa [(hf z hz).analyticOrderAt_eq_zero]
  have hfin : analyticOrderAt f z ≠ ⊤ := by
    intro e
    have := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall ..).isPreconnected hz (analyticOrderAt_eq_top.mp e)
    exact h₀ (this (mem_closedBall_self (by positivity)))
  lift analyticOrderAt f z to ℕ using hfin with n hn
  rw [hf.divisor_apply hz, ← hn]
  simp at hpos ⊢
  omega

private lemma radial (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 |r|))
    (h₀ : f 0 ≠ 0) (hM : 1 ≤ M) (hb : ∀ z ∈ closedBall (0:ℂ) |r|, ‖f z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall (0:ℂ) |r| ∧ f z = 0) :
    ∑ z ∈ s, (1 - ‖z‖/r) ≤ log M - log ‖f 0‖ := by
  have h : circleAverage (fun z => log ‖f z‖) 0 r ≤ log M := by
    refine circleAverage_mono_on_of_le_circle
      (hf.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm ?_
    intro z hz
    rcases eq_zero_or_norm_pos (f z) with e|e
    · simpa [e] using log_nonneg hM
    exact log_le_log e (hb z (sphere_subset_closedBall hz))
  rw [hf.circleAverage_log_norm hr.ne' h₀] at h
  let d := divisor f (closedBall 0 |r|)
  have hd := d.finiteSupport (isCompact_closedBall ..)
  have hs' : s ⊆ hd.toFinset := fun z hz => hd.mem_toFinset.mpr
    (ne_of_gt (one_pos.trans_le (divpos (hs z hz).1 hf h₀ (hs z hz).2)))
  rw [finsum_eq_sum_of_support_subset _ (s := hd.toFinset) ?_] at h
  swap
  · intro z hz
    exact hd.mem_toFinset.mpr (fun he => hz (by simp [show divisor _ _ z = 0 from he]))

  simp only [zero_sub, norm_neg, ← div_eq_mul_inv] at h
  have hl (z : ℂ) (hz : z ∈ hd.toFinset) : 0 ≤ log (r / ‖z‖) := by
    by_cases e : z = 0
    · simp [e]
    have hm : z ∈ closedBall (0:ℂ) |r| := by
      by_contra hn
      exact hd.mem_toFinset.mp hz (d.apply_eq_zero_of_notMem hn)
    exact log_nonneg ((one_le_div (norm_pos_iff.mpr e)).mpr (by simpa [abs_of_pos hr] using hm))
  refine le_trans ?_ (le_sub_iff_add_le.mpr h)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs' (fun z hz _ =>
    mul_nonneg (by exact_mod_cast hf.divisor_nonneg z) (hl z hz)))
  apply Finset.sum_le_sum
  intro z hz
  have ne : z ≠ 0 := fun e => h₀ (e ▸ (hs z hz).2)
  refine le_trans ?_ (le_mul_of_one_le_left (hl z (hs' hz))
    (by exact_mod_cast divpos (hs z hz).1 hf h₀ (hs z hz).2))
  rw [← inv_div ‖z‖ r, log_inv]
  linarith [log_le_sub_one_of_pos (div_pos (norm_pos_iff.mpr ne) hr)]

lemma blaschke (hf : AnalyticOnNhd ℂ f (ball 0 1)) (h₀ : f 0 ≠ 0)
    (hb : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ M)
    {I : Type*} {z : I → ℂ} (hi : Function.Injective z)
    (hz : ∀ i, ‖z i‖ < 1) (hn : ∀ i, f (z i) = 0) :
    Summable (fun i => 1 - ‖z i‖) := by
  refine summable_of_sum_le (c := log (max 1 M) - log ‖f 0‖) (fun i => sub_nonneg.mpr (hz i).le)
    (fun s => ?_)
  have ht : Tendsto (fun r => ∑ i ∈ s, (1 - ‖z i‖ / r)) (𝓝[<] 1) (𝓝 (∑ i ∈ s, (1 - ‖z i‖))) := by
    apply tendsto_finsetSum
    intro i _
    simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub
      ((tendsto_const_nhds (x := ‖z i‖)).div (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) one_ne_zero)
  apply le_of_tendsto ht
  have hi' : ∀ᶠ r in 𝓝 (1:ℝ), ∀ i ∈ s, ‖z i‖ ≤ r :=
    (eventually_all_finset _).mpr fun i _ => eventually_ge_nhds (hz i)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one),
    nhdsWithin_le_nhds hi'] with r (h : r < 1) (hr : 0 < r) hri

  have sub : closedBall (0:ℂ) |r| ⊆ ball 0 1 :=
    closedBall_subset_ball (by rwa [abs_of_pos hr])
  have := radial hr (hf.mono sub) h₀ (le_max_left 1 M)
    (fun z hz => (hb z (sub hz)).trans (le_max_right ..)) (s.image z) (by
      intro w hw
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨by simpa [abs_of_pos hr] using hri i hi, hn i⟩)
  rwa [Finset.sum_image hi.injOn] at this

open Chart

/-- Uniqueness on the open right half-plane. A sequence of distinct
real zeros ≥1 growing at most linearly. -/
lemma half_unique {C : ℝ}
    (hf : AnalyticOnNhd ℂ f {z | 0 < z.re}) (hb : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ M)
    {t : ℕ → ℝ} (hi : Function.Injective t) (ht : ∀ n, 1 ≤ t n)
    (hg : ∀ n, t n ≤ C * (n + 1)) (hn : ∀ n, f (t n) = 0) :
    EqOn f 0 {z | 0 < z.re} := by
  have hx (x : ℝ) (hx : 0 < x) (hx' : x < 1) : f x = 0 := by
    by_contra ne
    let ψ (z : ℂ) := x * ((1+z)/(1-z))
    have hd (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : 1-z ≠ 0 := by
      simpa [sub_eq_zero] using (show 1 ≠ z by rintro rfl; simp at hz)
    have hψ (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : 0 < (ψ z).re := by
      unfold ψ
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.div_re,
        ← add_div]
      refine mul_pos hx (div_pos ?_ (Complex.normSq_pos.mpr (hd _ hz)))
      simp
      have : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (by simpa using hz) (by decide)
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      linarith

    have hc : AnalyticOnNhd ℂ (f ∘ ψ) (ball 0 1) := by
      intro z hz
      refine (hf _ (hψ z hz)).comp ?_
      have := hd z hz
      unfold ψ
      fun_prop
    let w (n : ℕ) := (t n - x)/(t n + x)
    have hpn n : 0 < t n + x := by linarith [ht n]
    have hnorm n : ‖(w n : ℂ)‖ = w n :=
      Complex.norm_of_nonneg (div_nonneg (by linarith [ht n]) (hpn n).le)
    have hw n : ‖(w n : ℂ)‖ < 1 := by
      rw [hnorm]
      exact (div_lt_one (hpn n)).mpr (by linarith)
    have he n : ψ (w n) = t n := by
      unfold ψ
      suffices x * ((1+w n)/(1-w n)) = t n by exact_mod_cast this
      have : 1 - w n ≠ 0 := sub_ne_zero.mpr ((hnorm n).symm.trans_lt (hw n)).ne'
      rw [← mul_div_assoc, div_eq_iff this]
      unfold w
      field_simp [(hpn n).ne']
      ring
    have hs := blaschke hc (by simpa [ψ]) (fun z hz => hb _ (hψ z hz))
      (fun m n e => hi (Complex.ofReal_injective (by rw [← he, ← he, e]))) hw
      (fun n => by rw [Function.comp_apply, he, hn])
    simp_rw [hnorm] at hs

    apply Real.not_summable_one_div_natCast
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ (hs.mul_left ((C+1)/(2*x)))
    intro n
    push_cast
    rw [show 1 - w n = (2*x)/(t n+x) from by unfold w; field_simp [(hpn n).ne']; ring,
      div_mul_div_cancel₀ (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (hpn _)]
    linarith [hg n, Nat.cast_nonneg (α := ℝ) n]
  let y : ℝ := 1 / 2
  have hy : 0 < y := by norm_num [y]
  refine hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (isPathConnected_half _).isConnected.isPreconnected (show 0 < (y:ℂ).re from hy) ?_
  have ht : Tendsto Complex.ofReal (𝓝[≠] y) (𝓝[≠] (y:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx => Complex.ofReal_injective.ne hx)
  intro bad
  obtain ⟨x,ne,h⟩ := ((ht.eventually bad).and
    (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hy (show y < 1 by norm_num [y])))).exists
  exact ne (hx x h.1 h.2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
