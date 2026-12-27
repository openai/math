module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor.Taylor
import Mathlib.Analysis.Complex.Liouville

/-!
# The Taylor/pole expansion

Contribution of all noncentral poles in any closed disc, with Cauchy error.
-/

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor

@[expose] public noncomputable section

open Filter
open scoped Topology ENNReal

open Metric

variable (T U : Target)

def gap (z : ℂ) : ℝ := T.m z - U.m z

theorem small (r : ℝ) : {z | z ≠ 0 ∧ gap T U z ≠ 0 ∧ ‖z‖ ≤ r}.Finite := by
  apply ((T.spectrum.finite r).union (U.spectrum.finite r)).subset
  rintro z ⟨-, h, le⟩
  rw [T.spectrum.support, U.spectrum.support]
  have : z ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr le
  by_cases e : T.m z = 0
  · exact Or.inr ⟨this, fun (he : U.m z = 0) => h (by rw [gap, e, he, sub_self])⟩
  · exact Or.inl ⟨this, e⟩

def sites (r : ℝ) : Finset ℂ := (small T U r).toFinset

variable {T U} {z w : ℂ} {r : ℝ}

theorem mem_sites : z ∈ sites T U r ↔ z ≠ 0 ∧ gap T U z ≠ 0 ∧ ‖z‖ ≤ r :=
  Set.Finite.mem_toFinset _

private theorem away (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ≠ (0 : ℂ) := by
  rcases eq_or_ne z 0 with rfl|h
  · exact self_mem_nhdsWithin
  · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds

private theorem filled_mero (T : Target) : Meromorphic (filled T) := by
  intro z
  apply (analyticAt_id.meromorphicAt.mul (T.spectrum.extends_derivative.1 z)).congr
  filter_upwards [away z] with w hw
  rw [filled, _root_.ite_eq_right hw]; rfl

theorem filled_analytic (T : Target) : AnalyticAt ℂ (filled T) 0 := by
  apply (filled_mero T 0).analyticAt
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, filled, _root_.ite_eq_left rfl]
  apply (T.spectrum.residue 0).congr'
  filter_upwards [away 0] with w hw
  rw [filled, _root_.ite_eq_right hw, sub_zero]

private theorem filled_res (T : Target) (z : ℂ) :
    Tendsto (fun w => (w-z) * filled T w) (𝓝[≠] z) (𝓝 ((T.m z : ℂ) * z)) := by
  apply ((T.spectrum.residue z).mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).congr'
  filter_upwards [away z] with w hw
  rw [filled, _root_.ite_eq_right hw]
  dsimp; ring

private def term (c z w : ℂ) : ℂ := c * z / (z-w)

private theorem term_analytic (c : ℂ) (h : z ≠ w) : AnalyticAt ℂ (term c z) w :=
  analyticAt_const.div (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr h)

private theorem term_res (c z u : ℂ) :
    Tendsto (fun w => (w-u) * term c z w) (𝓝[≠] u) (𝓝 (if z = u then -(c * z) else 0)) := by
  split
  · next h =>
      subst u
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      have : z-w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
      rw [term]
      field_simp; ring
  · next h =>
      have : ContinuousAt (fun w => (w-u) * term c z w) u :=
        (continuousAt_id.sub continuousAt_const).mul (term_analytic c h).continuousAt
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using this.tendsto

private theorem term_iter (c : ℂ) (n : ℕ) (h : z ≠ w) :
    iteratedDeriv n (term c z) w = c * z * n.factorial / (z-w)^(n+1) := by
  induction n generalizing w with
  | zero => simp [term]
  | succ n ih =>
    have e : iteratedDeriv n (term c z) =ᶠ[𝓝 w] fun u => c * z * n.factorial / (z-u)^(n+1) := by
      filter_upwards [eventually_ne_nhds h.symm] with u hu
      exact ih hu.symm
    have d := ((hasDerivAt_id' w).const_sub z).pow (n+1)
    have : z-w ≠ 0 := sub_ne_zero.mpr h
    have d' := (hasDerivAt_const w (c * z * n.factorial)).div d (pow_ne_zero _ this)
    rw [iteratedDeriv_succ, e.deriv_eq, Nat.factorial_succ]
    refine d'.deriv.trans ?_
    dsimp
    push_cast
    field_simp; ring

private def model (T U : Target) (r : ℝ) : ℂ → ℂ :=
  ∑ z ∈ sites T U r, term (gap T U z) z

private theorem model_analytic : AnalyticAt ℂ (model T U r) 0 :=
  Finset.analyticAt_sum _ fun _ hz => term_analytic _ (mem_sites.mp hz).1

private def cleaned (T U : Target) (r : ℝ) : ℂ → ℂ :=
  filled T - filled U + model T U r

private theorem cleaned_mero : Meromorphic (cleaned T U r) := by
  intro z
  refine ((filled_mero T z).sub (filled_mero U z)).add (.sum fun _ _ => ?_)
  exact analyticAt_const.meromorphicAt.div
    (analyticAt_const.sub analyticAt_id).meromorphicAt

private theorem model_res (hz : ‖z‖ ≤ r) :
    Tendsto (fun w => (w-z) * model T U r w) (𝓝[≠] z)
      (𝓝 (-((gap T U z : ℂ) * z))) := by
  simp only [model, Finset.sum_apply, Finset.mul_sum]
  have h := tendsto_finsetSum (sites T U r) (fun u _ => term_res (gap T U u) u z)
  rw [Finset.sum_ite_eq'] at h
  by_cases hmem : z ∈ sites T U r
  · rwa [_root_.ite_eq_left hmem] at h
  · have : z = 0 ∨ gap T U z = 0 := by
      by_contra! h
      exact hmem (mem_sites.mpr ⟨h.1, h.2, hz⟩)
    rw [_root_.ite_eq_right hmem] at h
    have zero : -((gap T U z : ℂ) * z) = 0 := by
      rcases this with e | e <;> simp [e]
    rwa [zero]

-- Remove the zero-residue singularity by extending `(w - z) * f w` analytically across `z`.
private lemma removable {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z)
    (hr : Tendsto (fun w => (w-z) * f w) (𝓝[≠] z) (𝓝 0)) :
    AnalyticAt ℂ (fun w => limUnder (𝓝[≠] w) f) z := by
  let g w := limUnder (𝓝[≠] w) f
  let F (w : ℂ) := (w-z) * f w
  have e : F z = 0 := by simp [F]
  have hF : AnalyticAt ℂ F z := by
    apply ((analyticAt_id.sub analyticAt_const).meromorphicAt.mul hf).analyticAt
    change ContinuousAt F z
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, e]
    exact hr
  have ht : Tendsto f (𝓝[≠] z) (𝓝 (deriv F z)) := by
    refine hF.differentiableAt.hasDerivAt.tendsto_slope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [slope_def_field, e, sub_zero]
    exact (div_eq_iff (sub_ne_zero.mpr hw)).mpr (mul_comm _ _)
  have fg : f =ᶠ[𝓝[≠] z] g := by
    filter_upwards [hf.eventually_analyticAt] with w hw
    exact hw.continuousAt.continuousWithinAt.tendsto.limUnder_eq.symm
  apply (hf.congr fg).analyticAt
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, show g z = _ from ht.limUnder_eq]
  exact ht.congr' fg


private theorem cleaned_regular :
    ∃ f, AnalyticOnNhd ℂ f (closedBall 0 r) ∧ cleaned T U r =ᶠ[𝓝 0] f := by
  refine ⟨_, fun z hz => removable (cleaned_mero (r := r) (T := T) (U := U) z) ?_, ?_⟩
  · simp only [cleaned, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub]
    have h := ((filled_res T z).sub (filled_res U z)).add
      (model_res (T := T) (U := U) (mem_closedBall_zero_iff.mp hz))
    rwa [gap, Complex.ofReal_sub, ← sub_mul, add_neg_cancel] at h
  · have : AnalyticAt ℂ (cleaned T U r) 0 :=
      ((filled_analytic T).sub (filled_analytic U)).add model_analytic
    filter_upwards [this.eventually_analyticAt] with w hw
    exact hw.continuousAt.continuousWithinAt.tendsto.limUnder_eq.symm

def scaled (T U : Target) (x : ℝ) (n : ℕ) : ℂ :=
  (x : ℂ)^n * n * (c T n - c U n)

def wave (T U : Target) (s : Finset ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  ∑ z ∈ s, (gap T U z : ℂ) * ((x : ℂ) / z)^n

private theorem model_coeff (n : ℕ) (x : ℝ) :
    wave T U (sites T U r) x n =
      (x : ℂ)^n * (iteratedDeriv n (model T U r) 0 / n.factorial) := by
  rw [wave, model, iteratedDeriv_sum, Finset.sum_div, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun z hz => ?_
    have := (mem_sites.mp hz).1
    rw [term_iter _ _ this, sub_zero, div_pow]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp; ring
  · exact fun _ hz => (term_analytic _ (mem_sites.mp hz).1).contDiffAt

private theorem cleaned_coeff {n : ℕ} (hn : 0 < n) (x : ℝ) :
    scaled T U x n + wave T U (sites T U r) x n =
      (x : ℂ)^n * (iteratedDeriv n (cleaned T U r) 0 / n.factorial) := by
  have h (A : Target) : ContDiffAt ℂ n (filled A) 0 := (filled_analytic A).contDiffAt
  have k : ContDiffAt ℂ n (filled T - filled U) 0 := (h T).sub (h U)
  rw [model_coeff, cleaned, iteratedDeriv_add k model_analytic.contDiffAt,
    iteratedDeriv_sub (h T) (h U), scaled, c, c, ← sub_div]
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_assoc, mul_div_cancel₀ _ this]
  ring

/-- Scaled central coefficients, expanded over poles. Valid for every
radius, taking the contribution at sites on the boundary as well. -/
theorem expansion (T U : Target) (hr : 0 < r) :
    ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → ∀ n, 0 < n →
      ‖scaled T U x n + wave T U (sites T U r) x n‖ ≤ C * (x/r)^n := by
  obtain ⟨f, hf, e⟩ := cleaned_regular (T := T) (U := U) (r := r)
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, fun x hx n hn => ?_⟩
  have hd : DiffContOnCl ℂ f (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    exact hf.differentiableOn.mono closure_ball_subset_closedBall
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd
    fun z hz => hC _ (sphere_subset_closedBall hz)
  rw [cleaned_coeff hn, e.iteratedDeriv_eq, norm_mul, norm_div, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_natCast]
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h (by positivity)) (by positivity))
  apply le_of_eq
  have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [div_pow]; field_simp

variable (T U) {x : ℝ}

private theorem sites_right (x : ℝ) :
    ∃ s > x, sites T U s = sites T U x := by
  have : ∀ᶠ s in 𝓝 x, ∀ z ∈ sites T U (x+1), ‖z‖ ≤ s → ‖z‖ ≤ x := by
    rw [eventually_all_finset]
    intro z _
    rcases le_or_gt ‖z‖ x with le|lt
    · exact .of_forall fun _ _ => le
    · filter_upwards [gt_mem_nhds lt] with s hs le
      exact (not_le.mpr hs le).elim
  have event : ∀ᶠ s in 𝓝[>] x, s ∈ Set.Ioo x (x+1) := Ioo_mem_nhdsGT (by linarith)
  obtain ⟨s, hs, h⟩ := (event.and (this.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨s, hs.1, ?_⟩
  ext z
  rw [mem_sites, mem_sites]
  constructor <;> rintro ⟨a,b,c⟩ <;> refine ⟨a,b,?_⟩
  · exact h z (mem_sites.mpr ⟨a,b,c.trans hs.2.le⟩) c
  · exact c.trans hs.1.le

private theorem asymptotic (hx : 0 < x) :
    Tendsto (fun n => scaled T U x n + wave T U (sites T U x) x n) atTop (𝓝 0) := by
  obtain ⟨r, hr, e⟩ := sites_right T U x
  have rp := hx.trans hr
  obtain ⟨C, hC⟩ := expansion T U rp
  rw [e] at hC
  apply squeeze_zero_norm' ((eventually_gt_atTop 0).mono (hC x hx.le))
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one rp).mpr hr)).const_mul C

private def root (n : ℕ) := ‖c T n - c U n‖ ^ (n : ℝ)⁻¹

private theorem scaled_norm (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    ‖scaled T U x n‖ = n * (root T U n * x)^n := by
  rw [scaled, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le,
    Complex.norm_natCast, mul_pow, root, Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne']
  ring

variable {T U} {sample : ℕ → ℕ} {S : Set ℕ}

/-- An exponential improvement forces the wave to vanish asymptotically. -/
theorem wave_tendsto (hx : 0 < x) (hs : Tendsto sample atTop atTop)
    (h : rate T U sample S < (ENNReal.ofReal x)⁻¹) :
    Tendsto (fun j => wave T U (sites T U x) x (sample j))
      (atTop ⊓ 𝓟 S) (𝓝 0) := by
  let l := atTop ⊓ 𝓟 S
  have sl : Tendsto sample l atTop := hs.mono_left inf_le_left
  suffices k : Tendsto (fun j => scaled T U x (sample j)) l (𝓝 0) by
    simpa [Function.comp_def] using ((asymptotic T U hx).comp sl).sub k
  rw [← ENNReal.ofReal_inv_of_pos hx] at h
  obtain ⟨y, hy, lo, hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hyx : y * x < 1 := by
    rw [← lt_div_iff₀ hx, one_div]
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hi).1
  have t : Tendsto (fun n : ℕ => n * (y*x)^n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hyx
  refine squeeze_zero_norm' ?_ (t.comp sl)
  unfold rate at lo
  filter_upwards [eventually_lt_of_limsup_lt lo, sl.eventually (eventually_gt_atTop 0)] with j hj hn
  have : root T U (sample j) < y := (ENNReal.ofReal_lt_ofReal_iff'.mp hj).1
  have : 0 ≤ root T U (sample j) := by unfold root; positivity
  rw [scaled_norm T U hx hn, Function.comp_apply]
  gcongr

theorem radius_le (hz : z ≠ 0) (hg : gap T U z ≠ 0) :
    radius T U ≤ ‖z‖ₑ :=
  iInf_le_of_le z (iInf_le_of_le hz (iInf_le _ (sub_ne_zero.mp hg)))

theorem radius_top : radius T U = ⊤ ↔ ∀ z, z ≠ 0 → T.m z = U.m z := by
  simp [radius]

theorem nearest (h : radius T U ≠ ⊤) :
    ∃ d > 0, ENNReal.ofReal d = radius T U ∧
      (sites T U d).Nonempty ∧ ∀ w ∈ sites T U d, ‖w‖ = d := by
  rw [Ne, radius_top] at h
  push Not at h
  obtain ⟨z, hz, hg⟩ := h
  obtain ⟨w, hw, min⟩ := Finset.exists_min_image (sites T U ‖z‖) norm
    ⟨z, mem_sites.mpr ⟨hz, sub_ne_zero.mpr hg, le_rfl⟩⟩
  obtain ⟨wn, wg, wz⟩ := mem_sites.mp hw
  have bound u (un : u ≠ 0) (ug : gap T U u ≠ 0) : ‖w‖ ≤ ‖u‖ := by
    by_contra! lt
    exact lt.not_ge (min _ (mem_sites.mpr ⟨un, ug, lt.le.trans wz⟩))
  refine ⟨‖w‖, norm_pos_iff.mpr wn, ?_, ⟨w, mem_sites.mpr ⟨wn, wg, le_rfl⟩⟩, ?_⟩
  · rw [ofReal_norm]
    refine le_antisymm ?_ (radius_le wn wg)
    refine le_iInf fun u => le_iInf fun un => le_iInf fun ug => ?_
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (bound u un (sub_ne_zero.mpr ug))
  · intro u hu
    obtain ⟨un, ug, uw⟩ := mem_sites.mp hu
    exact uw.antisymm (bound u un ug)

theorem radius_pos : 0 < radius T U := by
  by_cases h : radius T U = ⊤
  · simp [h]
  · obtain ⟨d, hd, e, -⟩ := nearest h
    exact e ▸ ENNReal.ofReal_pos.mpr hd

/-- The general upper bound, no hypotheses on sampling density. -/
theorem rate_le (T U : Target) (hs : Tendsto sample atTop atTop) (S : Set ℕ) :
    rate T U sample S ≤ (radius T U)⁻¹ := by
  by_contra! lt
  have := ENNReal.inv_lt_inv.mpr lt
  rw [inv_inv] at this
  obtain ⟨x, -, lo, hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp this
  have hx : 0 < x := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le lo)
  have empty : sites T U x = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨zn, zg, zx⟩ := mem_sites.mp hz
    apply hi.not_ge
    apply (radius_le zn zg).trans
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal zx
  have t : Tendsto (scaled T U x) atTop (𝓝 0) := by
    simpa [empty, wave] using asymptotic T U hx
  have := ENNReal.inv_lt_inv.mpr lo
  rw [inv_inv, ← ENNReal.ofReal_inv_of_pos hx] at this
  apply this.not_ge
  refine limsup_le_of_le (h := ?_)
  refine (hs.mono_left inf_le_left).eventually (p := fun n =>
    ENNReal.ofReal (root T U n) ≤ ENNReal.ofReal x⁻¹) ?_
  filter_upwards [t.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
    eventually_gt_atTop 0] with n h hn
  rw [dist_zero_right, scaled_norm T U hx hn] at h
  apply ENNReal.ofReal_le_ofReal
  rw [← one_div, le_div_iff₀ hx]
  by_contra! k
  exact h.not_ge (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (one_le_pow₀ k.le))

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor
