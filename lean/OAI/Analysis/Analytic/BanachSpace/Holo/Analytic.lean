module

public import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Holomorphic implies analytic in Banach spaces

Combine the `Holo` derivative estimates with the one-dimensional
Taylor series on complex lines.
-/

namespace OAI.Analysis.Analytic.BanachSpace.Holo

open Filter Metric
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable {f : E → F} {x : E}

private theorem line {R : ℝ} (hf : DifferentiableOn ℂ f (ball 0 R)) {y : E} (hy : ‖y‖ < R / 2) :
    HasSum (fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ => y)) (f y) := by
  have hp : 0 < R := by linarith [norm_nonneg y]
  let L := ContinuousLinearMap.toSpanSingleton ℂ y
  have hL : DifferentiableOn ℂ (f ∘ L) (ball 0 2) := by
    refine hf.comp L.differentiable.differentiableOn fun z hz => ?_
    have hz' : ‖z‖ < 2 := by simpa using hz
    rw [mem_ball, dist_zero_right]
    change ‖z • y‖ < R
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hz'.le (norm_nonneg y)).trans_lt (by linarith)
  have hsum := Complex.hasSum_taylorSeries_on_ball hL
    (show (1 : ℂ) ∈ ball 0 2 from by simp)
  have hiter n : iteratedDeriv n (f ∘ L) 0 = iteratedFDeriv ℂ n f 0 (fun _ => y) := by
    have hm : L 0 ∈ ball 0 R := by simpa using hp
    have ho := isOpen_ball.preimage L.continuous (t := ball (0 : E) R)
    rw [iteratedDeriv_eq_iteratedFDeriv,
      ← iteratedFDerivWithin_of_isOpen n ho (Set.mem_preimage.mpr hm),
      L.iteratedFDerivWithin_comp_right (contDiffOn isOpen_ball hf)
        isOpen_ball.uniqueDiffOn ho.uniqueDiffOn hm
        (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)),
      iteratedFDerivWithin_of_isOpen n isOpen_ball hm]
    simp [L]
  simp only [sub_zero, one_pow, one_smul, hiter] at hsum
  simpa [L] using hsum

private theorem at_zero (hf : ∀ᶠ y in 𝓝 (0 : E), DifferentiableAt ℂ f y) :
    AnalyticAt ℂ f 0 := by
  obtain ⟨M, hM⟩ := exists_gt ‖f 0‖
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp
    (hf.and (hf.self_of_nhds.continuousAt.norm.eventually (ge_mem_nhds hM)))
  have hd : DifferentiableOn ℂ f (ball 0 R) :=
    fun _ hy => (hball hy).1.differentiableWithinAt
  let p : FormalMultilinearSeries ℂ E F :=
    fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f 0
  let r : NNReal := ⟨R / (2 * Real.exp 1), by positivity⟩
  have hr : 0 < r := div_pos hR (by positivity)
  refine ⟨p, r, p.le_radius_of_bound (Real.exp 1 * M) ?_, by positivity, ?_⟩
  · intro n
    have hn := norm_iteratedFDeriv_le hR hd (fun _ hy => (hball hy).2) n
    change ‖(n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f 0‖ * (R / (2 * Real.exp 1)) ^ n ≤ _
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)).trans ?_
    have hM' := (norm_nonneg _).trans hM.le
    calc
      _ = ((n + 1 : ℝ) ^ n / n.factorial) * (M / Real.exp 1 ^ n) := by
        simp only [div_pow, mul_pow]
        field_simp
      _ ≤ Real.exp (n + 1) * (M / Real.exp 1 ^ n) := by
        gcongr
        exact Real.pow_div_factorial_le_exp _ (by positivity) _
      _ = Real.exp 1 * M := by rw [Real.exp_add, ← Real.exp_nat_mul, mul_one]; field_simp
  · intro y hy
    have hyn : ‖y‖ < (r : ℝ) := by simpa using hy
    have hr' : (r : ℝ) ≤ R / 2 := by
      change R / _ ≤ _
      gcongr
      exact le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by norm_num))
    rw [zero_add]
    exact line hd (hyn.trans_le hr')

/-- Complex differentiability on a neighborhood suffices. -/
public theorem analyticAt (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    AnalyticAt ℂ f x := by
  let g y := f (y + x)
  have hg : AnalyticAt ℂ g (x - x) := by
    rw [sub_self]
    have hlim : Tendsto (· + x) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (· + x) by fun_prop).tendsto 0
    exact at_zero ((hlim.eventually h).mono fun y hy =>
      hy.comp y (differentiableAt_id.add_const x))
  simpa [Function.comp_def, g] using hg.comp (f := (· - x)) (analyticAt_id.sub analyticAt_const)

/-- A locally uniformly bounded family of holomorphic functions
is analytic even into ℓ∞. -/
public theorem analytic_paths {I : Type*} {g : E → I → F}
    (hg : ∃ B, ∀ᶠ z in 𝓝 x, ∀ t, ‖g z t‖ ≤ B ∧ DifferentiableAt ℂ (g · t) z) :
    ∃ G : E → lp (fun _ : I => F) ⊤, AnalyticAt ℂ G x ∧
      ∀ᶠ z in 𝓝 x, ∀ t, G z t = g z t := by
  classical
  obtain ⟨B, hb⟩ := hg
  obtain ⟨U, hU, ho, hx⟩ := _root_.mem_nhds_iff.mp hb
  let G z : lp (fun _ : I => F) ⊤ := if h : z ∈ U then
      ⟨g z, memℓp_infty ⟨B, Set.forall_mem_range.mpr fun t => (hU h t).1⟩⟩
    else 0
  have e {z} (h : z ∈ U) (t) : G z t = g z t := by unfold G; rw [dite_eq_left h]
  have d : Tested F G U (max B 0) := by
    intro u hu v hv w hw a b c K hK h
    refine lp.norm_le_of_forall_le (by positivity) fun t => ?_
    change ‖a • G u t + b • G v t + c • G w t‖ ≤ _
    rw [e hu, e hv, e hw]
    exact h _ _ (fun _ hz => (hU hz t).2.differentiableWithinAt)
      (fun _ hz => (hU hz t).1.trans (le_max_left ..))
  have h := ho.eventually_mem hx
  exact ⟨G, analyticAt (h.mono fun _ hz =>
    (d.differentiableOn ho).differentiableAt (ho.mem_nhds hz)), h.mono fun _ => e⟩

end OAI.Analysis.Analytic.BanachSpace.Holo
