module

public import OAI.Analysis.Langlands.SchwartzDensity
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Approximation off a zero set
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter
open scoped SchwartzMap ContDiff

namespace OAI.Analysis.Langlands

open Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma jetGrowth_comp_dilate (g : 𝓢(F, G)) {p : E → F} (hp : Function.HasTemperateGrowth p)
    (N : ℕ) :
    ∃ d C, ∀ t : ℝ, 1 ≤ t → JetGrowth (fun x ↦ g (t • p x)) N d (C * t^N) := by
  obtain ⟨d, K, hK, hk⟩ := hp.norm_iteratedFDeriv_le_uniform N
  let S := schwartzBound N g
  have hS : 0 ≤ S := apply_nonneg ..
  refine ⟨d*N, N.factorial * S * (1+K)^N, fun t ht n hn x ↦ ?_⟩
  have ht' : 0 ≤ t := zero_le_one.trans ht
  let L : F →L[ℝ] F := t • ContinuousLinearMap.id ℝ F
  have hL : ‖L‖ ≤ t := by
    apply L.opNorm_le_bound ht'
    intro y
    change ‖t • y‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg ht']
  have hD : 1 ≤ (1+K)*(1+‖x‖)^d :=
    one_le_mul_of_one_le_of_one_le (by simpa) (one_le_pow₀ (by simp))
  refine (norm_iteratedFDeriv_comp_le ((g.smooth ⊤).comp L.contDiff) hp.1
    (WithTop.coe_le_coe.mpr le_top) x (C := S * t^N) (D := (1+K)*(1+‖x‖)^d)
    ?_ ?_).trans ?_
  · intro i hi
    refine (norm_jet_comp_clm (g.smooth ⊤) L i (p x)).trans (mul_le_mul ?_ ?_ (by positivity) hS)
    · simpa using jetGrowth_schwartz g N i (hi.trans hn) (L (p x))
    · exact (pow_le_pow_left₀ (norm_nonneg L) hL i).trans (pow_le_pow_right₀ ht (hi.trans hn))
  · intro i hi hi'
    refine (hk i (hi'.trans hn) x).trans (le_trans ?_ (le_self_pow₀ hD (by omega)))
    gcongr; linarith
  · calc
      _ ≤ N.factorial * (S*t^N) * ((1+K)*(1+‖x‖)^d)^N := by
        gcongr
      _ = _ := by rw [mul_pow, pow_mul]; ring

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {p : E → 𝕜} {f h : 𝓢(E, F)} {N M : ℕ} {ε : ℝ}

private lemma error_cutoff (hp : Function.HasTemperateGrowth p)
    (hh : ∀ x, h x = p x ^ M • f x) (hM : N < M) (hε : 0 < ε) :
    ∃ (e : 𝓢(E, F)) (t : ℝ), (∀ x, e x = cutoffBump 𝕜 (t • p x) • h x) ∧
      schwartzBound N e < ε := by
  let g : 𝓢(𝕜, 𝕜) :=
    HasCompactSupport.toSchwartzMap (f := fun z ↦ cutoffBump 𝕜 z • z ^ M)
      ((cutoffBump 𝕜).hasCompactSupport.smul_right) ((cutoffBump 𝕜).contDiff.smul (by fun_prop))
  obtain ⟨d, C, hC⟩ := jetGrowth_comp_dilate g hp N
  let B : 𝕜 →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ 𝕜
  let K := ‖B‖ * (2^N * (C * (2^(N+d) * schwartzBound (N+d) f)))
  obtain ⟨t, ht⟩ := exists_gt (max 1 (K/ε))
  have ht1 := (lt_of_le_of_lt (le_max_left ..) ht).le
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htp : Function.HasTemperateGrowth (fun x ↦ t • p x) := by fun_prop
  have hb : Function.HasTemperateGrowth (fun x ↦ cutoffBump 𝕜 (t • p x)) :=
    ((cutoffBump 𝕜).hasCompactSupport.hasTemperateGrowth (cutoffBump 𝕜).contDiff).comp htp
  let e := SchwartzMap.smulLeftCLM F (fun x ↦ cutoffBump 𝕜 (t • p x)) h
  have he (x : E) : e x = cutoffBump 𝕜 (t • p x) • h x :=
    SchwartzMap.smulLeftCLM_apply_apply hb h x
  refine ⟨e, t, he, ?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ t^M by positivity)
  rw [← Real.norm_of_nonneg (show 0 ≤ t^M by positivity), ← map_smul_eq_mul,
    Real.norm_of_nonneg (show 0 ≤ t^M by positivity)]
  have eqn (x : E) : (t^M • e) x = B (g (t • p x)) (f x) := by
    change t^M • e x = (cutoffBump 𝕜 (t • p x) • (t • p x)^M) • f x
    rw [he, hh, smul_pow, smul_assoc, smul_assoc, smul_comm (t^M)]
  refine (schwartzBound_bilin B ((g.smooth ⊤).comp htp.1) (hC t ht1) f _ eqn).trans_lt ?_
  calc
    _ = t^N * K := by unfold K; ring
    _ < t^N * (t * ε) := mul_lt_mul_of_pos_left
      ((div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right ..) ht)) (by positivity)
    _ ≤ _ := by rw [← mul_assoc, ← pow_succ]; gcongr; exact hM

/-- Approximate `p^M • f` up to order `N < M` off the zero set of `p`. -/
lemma schwartz_approx_off_zero [FiniteDimensional ℝ E]
    (hp : Function.HasTemperateGrowth p)
    (hh : ∀ x, h x = p x ^ M • f x) (hM : N < M) (hε : 0 < ε) :
    ∃ g : 𝓢(E, F), HasCompactSupport (⇑g) ∧
      tsupport (⇑g) ⊆ tsupport (⇑h) ∩ {x | p x ≠ 0} ∧
      schwartzBound N (h-g) < ε := by
  obtain ⟨e, t, he, he'⟩ := error_cutoff hp hh hM hε
  have ht : Tendsto (fun n ↦ schwartzBound N (h - (cutoffTest n (h-e)).toSchwartzMap))
      atTop (𝓝 (schwartzBound N e)) := by
    have hlim := (continuous_schwartzBound N).tendsto (h-(h-e)) |>.comp
      (tendsto_const_nhds.sub (tendsto_cutoffTest (h-e)))
    simpa only [sub_sub_cancel, Function.comp_def] using hlim
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he')).exists
  refine ⟨(cutoffTest n (h-e)).toSchwartzMap, (cutoffTest n (h-e)).hasCompactSupport, ?_, hn⟩
  intro x hx
  constructor
  · by_contra hnot
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
    change h y = 0 at hy
    change schwartzCutoff n y • (h y - e y) = 0
    rw [he, hy, smul_zero, sub_self, smul_zero]
  · intro hp0
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    have hl : Tendsto (fun y ↦ t • p y) (𝓝 x) (𝓝 0) := by
      simpa [hp0] using (hp.1.continuous.tendsto x).const_smul t
    filter_upwards [hl.eventually (cutoffBump 𝕜).eventuallyEq_one] with y hy
    change cutoffBump 𝕜 (t • p y) = 1 at hy
    change schwartzCutoff n y • (h y - e y) = 0
    rw [he, hy, one_smul, sub_self, smul_zero]

end OAI.Analysis.Langlands
