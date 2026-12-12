module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Dominant exponential

Selection sublemma for a:weighted in the manuscript (dominance and phase part). We work with a
*finite* list of terms
`C g z * exp((z-1)(T-u) + (c T / 2)(z-1)^2)`,
indexed by `z ∈ S`. `T` is large, `u` can vary in `[0, radius * T]`, and `g` is a choice.
At one distinguished `z`, the real part of the exponent at `u=0` exceeds a target.

Real exponents completely order the terms (up to conjugation) for generic `u/T`. Here we use
generic `u/T` rather than generic `c`, so that there is no difficulty if the selection of
the finite list `S` depends on `c`. Thus on an interval of `u/T` we have uniform strict
dominance by a single `z` (possibly paired with its conjugate), exceeding the target.
Then by choosing `g` we can get positivity of the leading contribution (and hence of
the whole sum) on a regularly spaced family of intervals of `u`. For a real leader
we use that its amplitudes `C g z` can't all have negative sign.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection

noncomputable section

open Filter Real Set Topology
open scoped ComplexConjugate

/-- Exponent in the explicit formula. -/
@[expose] public def phase (c T u : ℝ) (z : ℂ) : ℂ :=
  (z - 1) * (T - u) + c * T / 2 * (z - 1) ^ 2

/-- Real part of the exponent divided by `T`, as a function of `u/T`. -/
@[expose] public def score (c : ℝ) (z : ℂ) (v : ℝ) : ℝ :=
  (z.re - 1) * (1 - v) + c / 2 * ((z.re - 1) ^ 2 - z.im ^ 2)

variable {c : ℝ} {S : Finset ℂ}

lemma re_phase (c T u : ℝ) (z : ℂ) (hT : T ≠ 0) :
    (phase c T u z).re = score c z (u / T) * T := by
  simp [phase, score, pow_two]
  field_simp

lemma score_cont (c : ℝ) (z : ℂ) : Continuous (score c z) := by
  unfold score
  fun_prop

/-- For generic small positive `v`, the scores distinguish all the given distinct
points (except conjugates). -/
lemma scores_tie (hc : 0 < c) :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ z ∈ S, ∀ w ∈ S,
      score c z v = score c w v → z = w ∨ z = conj w := by
  rw [S.eventually_all]
  intro z _
  rw [S.eventually_all]
  intro w _
  by_cases h : score c z 0 = score c w 0
  · filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v) using by
      intro hv'
      unfold score at h hv'
      have hreal : z.re = w.re := mul_right_cancel₀ hv.ne' (by linarith)
      rw [hreal] at h
      have him : z.im ^ 2 = w.im ^ 2 := mul_left_cancel₀ hc.ne' (by linarith)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with hi | hi
      · left; exact Complex.ext hreal hi
      · right; exact Complex.ext hreal hi
  · have h' := ((score_cont c z).sub (score_cont c w)).continuousAt.eventually_ne
      (show (score c z 0 - score c w 0) ≠ 0 from sub_ne_zero.mpr h)
    filter_upwards [h'.filter_mono nhdsWithin_le_nhds] using fun v hv e =>
      (sub_ne_zero.mp hv e).elim

/-- Find a leader and a whole interval of `u/T` on which it has a strict lead. -/
lemma leading_score (hc : 0 < c) {B radius : ℝ} (hr : 0 < radius)
    {ρ : ℂ} (hρ : ρ ∈ S) (hB : B < score c ρ 0) :
    ∃ z ∈ S, ∃ a b gap, 0 < a ∧ a < b ∧ b < radius ∧ 0 < gap ∧
      ∀ v ∈ Icc a b, B + gap ≤ score c z v ∧
        ∀ w ∈ S, w ≠ z → w ≠ conj z → score c w v + gap ≤ score c z v := by
  have hy : ∀ᶠ y in 𝓝[>] (0 : ℝ), B < score c ρ y :=
    ((score_cont c ρ).continuousAt.eventually (lt_mem_nhds hB)).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, hy, ⟨hy₀, hyr⟩, hsep⟩ :=
    (hy.and ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).and (scores_tie (S := S) hc))).exists
  obtain ⟨z, hz, hmax⟩ := S.exists_max_image (fun z => score c z y) ⟨ρ, hρ⟩
  have htop : ∀ᶠ v in 𝓝 y, B + (v - y) < score c z v :=
    (continuousAt_const.add (continuousAt_id.sub continuousAt_const)).eventually_lt
      (score_cont c z).continuousAt (by simpa using hy.trans_le (hmax _ hρ))
  have hrest : ∀ᶠ v in 𝓝 y, ∀ w ∈ S, w ≠ z → w ≠ conj z →
      score c w v + (v - y) < score c z v := by
    rw [S.eventually_all]
    intro w hw
    rw [eventually_all]
    intro hwz
    rw [eventually_all]
    intro hwz'
    apply ((score_cont c w).continuousAt.add
      (continuousAt_id.sub continuousAt_const)).eventually_lt (score_cont c z).continuousAt
    have : score c w y < score c z y := (hmax w hw).lt_of_ne (by
      intro e
      exact (hsep w hw z hz e).elim hwz hwz')
    simpa
  obtain ⟨b, hyb, hb⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds ((eventually_lt_nhds hyr).and (htop.and hrest)))
  obtain ⟨a, hya, hab⟩ := exists_between hyb
  refine ⟨z, hz, a, b, a - y, hy₀.trans hya, hab, (hb (right_mem_Icc.mpr hyb.le)).1,
    sub_pos.mpr hya, ?_⟩
  rintro v ⟨hav, hvb⟩
  obtain ⟨_, htop', hrest'⟩ := hb ⟨hya.le.trans hav, hvb⟩
  exact ⟨by linarith, fun w hw hwz hwz' => by linarith [hrest' w hw hwz hwz']⟩

lemma cos_interval_pos {γ : ℝ} (hγ : 0 < γ) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ θ t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), 1 / 2 ≤ cos (θ - γ * u) := by
  have h : ∀ᶠ v in 𝓝 (0 : ℝ), 1 / 2 < cos (-γ * v) :=
    (show ContinuousAt (fun v => cos (-γ * v)) 0 from by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  obtain ⟨ℓ, hℓ, hinterval⟩ :=
    mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds h)
  have hperiod : 0 < 2 * π / γ := by positivity
  refine ⟨2 * π / γ + ℓ, ℓ, add_pos hperiod hℓ, hℓ, fun θ t => ?_⟩
  obtain ⟨n, ⟨hn, hn'⟩, _⟩ := existsUnique_add_zsmul_mem_Ico hperiod (θ / γ) t
  let x := θ / γ + n • (2 * π / γ)
  refine ⟨x, hn, by simpa [x, add_assoc] using add_le_add_left hn'.le ℓ, ?_⟩
  rintro u ⟨hu, hu'⟩
  have he : θ - γ * u = -γ * (u - x) - n * (2 * π) := by
    simp only [x, zsmul_eq_mul]
    field_simp
    ring
  rw [he, cos_sub_int_mul_two_pi]
  have : 1 / 2 < cos (-γ * (u - x)) := hinterval ⟨by linarith, by linarith⟩
  exact this.le

/-- Good-phase windows of positive length in every sufficiently long block. -/
lemma phase_windows (c : ℝ) (z A : ℂ) (harg : z.im = 0 → A.arg = 0) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), 1 / 2 ≤ cos (A.arg + (phase c T u z).im) := by
  have lin (T u : ℝ) :
      A.arg + (phase c T u z).im = A.arg + (phase c T 0 z).im - z.im * u := by
    simp [phase]
    ring
  rcases lt_trichotomy 0 z.im with h | h | h
  · obtain ⟨L, ℓ, hL, hℓ, hw⟩ := cos_interval_pos h
    refine ⟨L, ℓ, hL, hℓ, fun T t => ?_⟩
    obtain ⟨x, lo, hi, hx⟩ := hw (A.arg + (phase c T 0 z).im) t
    exact ⟨x, lo, hi, fun u hu => by rw [lin]; exact hx _ hu⟩
  · refine ⟨1, 1, one_pos, one_pos, fun T t => ⟨t, le_rfl, le_rfl, fun u _ => ?_⟩⟩
    norm_num [phase, harg h.symm, ← h, pow_two]
  · obtain ⟨L, ℓ, hL, hℓ, hw⟩ := cos_interval_pos (neg_pos.mpr h)
    refine ⟨L, ℓ, hL, hℓ, fun T t => ?_⟩
    obtain ⟨x, lo, hi, hx⟩ := hw (-(A.arg + (phase c T 0 z).im)) t
    refine ⟨x, lo, hi, fun u hu => ?_⟩
    rw [lin, ← cos_neg]
    convert hx u hu using 2
    ring

lemma leading_term (A e : ℂ) (hcos : 1 / 2 ≤ cos (A.arg + e.im)) :
    (‖A‖ / 2) * exp e.re ≤ (A * Complex.exp e).re := by
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I A, mul_assoc, ← Complex.exp_add]
  simpa [Complex.exp_re, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hcos (mul_nonneg (norm_nonneg A) (exp_pos e.re).le)

/-- Once the coefficient and leader are fixed and nonzero, strict dominance of the score
implies that the real exponential sum beats the target for good phases. -/
lemma sum_lower_bound {z : ℂ} (hz : z ∈ S) (C : ℂ → ℂ) (hnz : C z ≠ 0)
    (hconj : C (conj z) = conj (C z)) {B gap : ℝ} (hgap : 0 < gap) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      B + gap ≤ score c z (u / T) →
      (∀ w ∈ S, w ≠ z → w ≠ conj z → score c w (u / T) + gap ≤ score c z (u / T)) →
      1 / 2 ≤ cos ((C z).arg + (phase c T u z).im) →
      exp (B * T) ≤ ∑ w ∈ S, (C w * Complex.exp (phase c T u w)).re := by
  classical
  let K := ∑ w ∈ S.erase z, ‖C w‖
  have hsmall : ∀ᶠ T in atTop, (1 + K) * exp (-gap * T) ≤ ‖C z‖ / 2 := by
    have hl : Tendsto (fun T => exp (-gap * T)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hgap))
    exact (hl.const_mul (1 + K)).eventually (ge_mem_nhds (by rw [mul_zero]; positivity))
  filter_upwards [hsmall, eventually_gt_atTop 0] with T hsmall hT u hB hrest hcos
  -- The minor terms are down by an exponential factor compared to `lead`.
  let lead := exp (phase c T u z).re
  let minor := exp (-gap * T) * lead
  have lead_nn : 0 ≤ lead := (exp_pos _).le
  have minor_nn : 0 ≤ minor := by unfold minor; positivity
  have hlead : ‖C z‖ / 2 * lead ≤ (C z * Complex.exp (phase c T u z)).re :=
    leading_term _ _ hcos
  have minor_bound {s} (hs : s + gap ≤ score c z (u / T)) : exp (s * T) ≤ minor := by
    unfold minor lead
    rw [← exp_add, re_phase _ _ _ _ hT.ne', exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hs hT.le]
  have htail : -(K * minor) ≤
      ∑ w ∈ S.erase z, (C w * Complex.exp (phase c T u w)).re := by
    dsimp only [K]
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    rcases eq_or_ne w (conj z) with rfl | hwz
    · have hphase : phase c T u (conj z) = conj (phase c T u z) := by simp [phase, map_ofNat]
      rw [hphase, hconj, Complex.exp_conj, ← map_mul, Complex.conj_re]
      exact (neg_nonpos.mpr (by positivity)).trans (le_trans (by positivity) hlead)
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
    rw [neg_le]
    apply le_trans (le_trans (neg_le_abs _) (Complex.abs_re_le_norm _))
    rw [norm_mul, Complex.norm_exp, re_phase _ _ _ _ hT.ne']
    exact mul_le_mul_of_nonneg_left (minor_bound (hrest _ hmem hne hwz)) (norm_nonneg _)
  -- Thus the sum meets the target.
  have hlast : minor + K * minor ≤ ‖C z‖ / 2 * lead := by
    simpa [minor, mul_assoc, add_mul] using mul_le_mul_of_nonneg_right hsmall lead_nn
  rw [← Finset.add_sum_erase _ _ hz]
  linarith [minor_bound hB]

variable {G : Type*} [Fintype G]

lemma choose_coefficient {z : ℂ} (C : G → ℂ → ℂ) (hnz : ∃ g, C g z ≠ 0)
    (hconj : ∀ g, C g (conj z) = conj (C g z)) (hsum : z.im = 0 → ∑ g, C g z = 0) :
    ∃ g, C g z ≠ 0 ∧ (z.im = 0 → (C g z).arg = 0) := by
  obtain ⟨g, hg⟩ := hnz
  by_cases h : z.im = 0
  swap
  · exact ⟨g, hg, fun H => (h H).elim⟩
  have him (k) : (C k z).im = 0 := Complex.conj_eq_iff_im.mp (by
    rw [← hconj, Complex.conj_eq_iff_im.mpr h])
  have hpos : ∃ k, 0 < (C k z).re := by
    by_contra! hnonpos
    have : ∑ k, (C k z).re < 0 :=
      Finset.sum_neg' (fun _ _ => hnonpos _) ⟨g, Finset.mem_univ _, (hnonpos g).lt_of_ne
        (fun e => hg (Complex.ext e (him _)))⟩
    rw [← Complex.re_sum, hsum h, Complex.zero_re] at this
    exact lt_irrefl _ this
  obtain ⟨k, hk⟩ := hpos
  exact ⟨k, fun e => by simp [e] at hk, fun _ => Complex.arg_eq_zero_iff.mpr ⟨hk.le, him _⟩⟩

/-- A regularly spaced family of windows with large real part of the exponential sum.
For all large `T`, in every block of some fixed length `L` contained in `[a*T,b*T]`
there is a good window of fixed positive length `ℓ`. -/
public theorem dominant_windows (hc : 0 < c) {B radius : ℝ} (hr : 0 < radius)
    {ρ : ℂ} (hρ : ρ ∈ S) (hB : B < score c ρ 0)
    (C : G → ℂ → ℂ) (hnz : ∀ z ∈ S, ∃ g, C g z ≠ 0)
    (hconj : ∀ z ∈ S, ∀ g, C g (conj z) = conj (C g z))
    (hsum : ∀ z ∈ S, z.im = 0 → ∑ g, C g z = 0) :
    ∃ g : G, ∃ a b L ℓ : ℝ, 0 < a ∧ a < b ∧ b < radius ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ᶠ T in atTop, ∀ t, a * T ≤ t → t + L ≤ b * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ),
          exp (B * T) ≤ ∑ z ∈ S, (C g z * Complex.exp (phase c T u z)).re := by
  obtain ⟨z, hz, a, b, gap, ha, hab, hb, hgap, hs⟩ := leading_score hc hr hρ hB
  obtain ⟨g, hnz', harg⟩ := choose_coefficient C (hnz z hz) (hconj z hz) (hsum z hz)
  obtain ⟨L, ℓ, hL, hℓ, hwin⟩ := phase_windows c z (C g z) harg
  refine ⟨g, a, b, L, ℓ, ha, hab, hb, hL, hℓ, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    sum_lower_bound (c := c) (B := B) hz (C g) hnz' (hconj z hz g) hgap] with T hT hsum' t ht ht'
  obtain ⟨x, hx, hx', hw⟩ := hwin T t
  refine ⟨x, hx, hx', fun u hu => ?_⟩
  have hinter : u / T ∈ Icc a b :=
    ⟨(le_div_iff₀ hT).mpr ((ht.trans hx).trans hu.1),
     (div_le_iff₀ hT).mpr ((hu.2.trans hx').trans ht')⟩
  exact hsum' u (hs _ hinter).1 (hs _ hinter).2 (hw _ hu)

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection
