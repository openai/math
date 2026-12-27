module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.PlumeOps
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Truncation of a cusp arc
`Quill.short k` retains through degree k+1. Its location near a cusp
is exponentially close to the original, uniformly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open PowerSeries Filter Topology
open scoped Real

section tail
variable {E : Type*} [NormedAddCommGroup E]

lemma tail_bound {f : ℕ → E} {a : E} (hf : HasSum f a) {r M : ℝ}
    (hr : 0 ≤ r) (hs : r ≤ 1/2) (hb : ∀ n, ‖f n‖ ≤ M * r^n) (n : ℕ) :
    ‖a - ∑ i ∈ Finset.range n, f i‖ ≤ 2 * M * r^n := by
  have h := (hasSum_nat_add_iff' n).mpr hf
  have hM : 0 ≤ M * r^n := le_trans (norm_nonneg _) (hb n)
  rw [mul_assoc,mul_comm 2]
  refine (h.norm_le_of_bounded ((hasSum_geometric_of_lt_one hr (by linarith)).mul_left
    (M * r^n)) ?_).trans (mul_le_mul_of_nonneg_left ?_ hM)
  · intro i; rw [mul_assoc, ← pow_add, Nat.add_comm n]; apply hb
  · rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

end tail

lemma tail_series {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 0, ∀ n : ℕ,
      ‖f x - ∑ i ∈ Finset.range (n+1), coeff i (series f) * x^i‖ ≤ (C * ‖x‖)^(n+1) := by
  obtain ⟨r,hr,M,h⟩ := bounds_series hf
  let m := max 1 (2*M)
  have hm : 1 ≤ m := le_max_left _ _
  refine ⟨m/r,div_pos (by linarith) hr,?_⟩
  filter_upwards [eventually_hasSum hf, Metric.ball_mem_nhds 0 (half_pos hr)] with x hx hxr
  rw [Metric.mem_ball, dist_zero_right] at hxr
  intro n
  have hb (i : ℕ) : ‖coeff i (series f) * x^i‖ ≤ M * (‖x‖/r)^i := by
    rw [norm_mul,norm_pow,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h _) (by positivity)
  refine (tail_bound hx (by positivity) ((div_le_iff₀ hr).mpr (by linarith)) hb _).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_self_pow₀ hm (by omega)))
    (by positivity)

namespace Quill
variable (w : Quill) (k : ℕ)

/-- Taylor polynomial of unit. -/
def clip (x : ℂ) := ∑ i ∈ Finset.range (k+1), coeff i (series w.unit) * x^i

@[simp] lemma clip_zero : w.clip k 0 = 1 := by
  simp [clip,Finset.sum_range_succ', coeff_zero_eq_constantCoeff, constantCoeff_series w.analytic_unit]

lemma plume_clip : Plume (w.clip k) := by
  refine Plume.fun_sum fun i _ => ?_
  obtain ⟨a,ha⟩ := w.plume_unit.coeff_alg i
  rw [← ha]
  exact (Plume.id.pow i).fun_const_mul a

lemma analyticAt_clip (x : ℂ) : AnalyticAt ℂ (w.clip k) x := by
  unfold clip; fun_prop

def short : Quill where
  f x := x * w.clip k x
  zero := zero_mul _
  plume := Plume.id.mul (w.plume_clip k)
  deriv := by
    rw [deriv_fun_mul (c := fun x : ℂ => x) (by fun_prop) (w.analyticAt_clip _ _).differentiableAt]
    simp

lemma short_unit : (w.short k).unit = w.clip k := by
  ext x
  by_cases hx : x = 0
  · simp [hx]
  exact mul_left_cancel₀ hx ((w.short k).mul_unit _)

lemma clip_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 0, ∀ n : ℕ,
      ‖w.unit x - w.clip n x‖ ≤ (C * ‖x‖)^(n+1) := tail_series w.analytic_unit

lemma clip_nhds {P : ℂ → Prop} (h : ∀ᶠ x in 𝓝 1, P x) :
    ∀ᶠ x in 𝓝 0, ∀ n, P (w.clip n x) := by
  obtain ⟨C,hC,herr⟩ := w.clip_error
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp h
  have hu : Tendsto w.unit (𝓝 0) (𝓝 1) := by simpa using w.analytic_unit.continuousAt.tendsto
  have ht : Tendsto (fun x : ℂ => C * ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0:ℂ)).const_mul C
  filter_upwards [herr,hu.eventually (Metric.ball_mem_nhds 1 (half_pos hr)),
    ht.eventually (gt_mem_nhds (lt_min zero_lt_one (half_pos hr)))] with x he hx hx'
  intro n
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hx'
  refine h ((dist_triangle_left _ _ (w.unit x)).trans_lt ?_)
  rw [dist_eq_norm]
  exact (add_lt_add ((he n).trans_lt ((pow_le_of_le_one (by positivity) h1.le (by omega)).trans_lt h2))
    hx).trans_eq (add_halves _)

private lemma analytic_qlog : AnalyticAt ℂ qlog 1 :=
  analyticAt_const.mul (analyticAt_id.clog (by simp))

lemma short_bend_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 0, ∀ n : ℕ,
      dist (w.bend x) ((w.short n).bend x) ≤ (C * ‖x‖)^(n+1) := by
  obtain ⟨C,hC,herr⟩ := w.clip_error
  obtain ⟨K,s,hs,hK⟩ := analytic_qlog.contDiffAt.exists_lipschitzOnWith
  refine ⟨max ↑K 1 * C,by positivity,?_⟩
  have hu : Tendsto w.unit (𝓝 0) (𝓝 1) := by simpa using w.analytic_unit.continuousAt.tendsto
  filter_upwards [herr,hu.eventually hs,w.clip_nhds hs] with x he hx hx'
  intro n
  rw [bend,bend,short_unit,mul_assoc,mul_pow]
  refine (hK.dist_le_mul _ hx _ (hx' n)).trans ?_
  exact mul_le_mul ((le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) (by omega)))
    (by rw [dist_eq_norm]; exact he _) dist_nonneg (by positivity)

lemma short_bend_nhds {P : ℂ → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∀ᶠ x in 𝓝 0, ∀ n, P ((w.short n).bend x) := by
  have ht : Tendsto qlog (𝓝 1) (𝓝 0) := by
    simpa [qlog,Function.Periodic.invQParam] using analytic_qlog.continuousAt.tendsto
  simpa only [bend,short_unit] using w.clip_nhds (ht.eventually h)

lemma short_bend_analytic :
    ∀ᶠ x in 𝓝 0, ∀ n, AnalyticAt ℂ (w.short n).bend x := by
  filter_upwards [w.clip_nhds analytic_qlog.eventually_analyticAt] with x hx n
  unfold bend
  rw [short_unit]
  exact (hx n).comp (w.analyticAt_clip ..)

lemma short_qexp_loc :
    ∀ᶠ z in high, ∀ n, qexp ((w.short n).loc z) = (w.short n).f (qexp z) := by
  have h : ∀ᶠ x in 𝓝 0, ∀ n, (w.short n).unit x ≠ 0 := by
    simp only [short_unit]
    exact w.clip_nhds (eventually_ne_nhds one_ne_zero)
  filter_upwards [qexp_tendsto_zero.eventually h] with z hz n
  rw [loc,qexp_add,bend,qexp_qlog (hz n),mul_unit]

lemma short_loc_error :
    ∀ᶠ z in high, ∀ n : ℕ,
      dist (w.loc z) ((w.short n).loc z) ≤ Real.exp (-z.im * (n+1)) := by
  obtain ⟨C,hC,he⟩ := w.short_bend_error
  filter_upwards [qexp_tendsto_zero.eventually he, high_im 0, high_im (Real.log C)] with z he' hz hz'
  intro n
  rw [loc,loc,dist_add_left, ← Nat.cast_add_one, mul_comm, Real.exp_nat_mul]
  refine (he' n).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [norm_qexp, ← Real.exp_log hC, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [Real.two_le_pi]

lemma short_loc_close {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in high, ∀ n, dist ((w.short n).loc z) z < r := by
  filter_upwards [qexp_tendsto_zero.eventually (w.short_bend_nhds (Metric.ball_mem_nhds 0 hr))] with z hz n
  simpa [loc,dist_eq_norm,Metric.mem_ball] using hz n

lemma short_loc_high {P : ℂ → Prop} (h : ∀ᶠ z in high, P z) :
    ∀ᶠ z in high, ∀ n, P ((w.short n).loc z) := by
  obtain ⟨Y,hY⟩ := eventually_high.mp h
  filter_upwards [w.short_loc_close zero_lt_one,high_im (Y+1)] with z hz hz' n
  apply hY
  have h := (Complex.im_le_norm (z - (w.short n).loc z)).trans_lt
    (by rw [← dist_eq_norm,dist_comm]; exact hz n)
  rw [Complex.sub_im] at h
  linarith

end Quill

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
