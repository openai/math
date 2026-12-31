module

public import OAI.Analysis.Langlands.SchwartzDensity

/-!
# Point-supported tempered distributions depend on finite jets
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped SchwartzMap ContDiff

namespace OAI.Analysis.Langlands

open Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma norm_jet_le_of_vanish {f : E → F} (hf : ContDiff ℝ ∞ f) {N : ℕ} {x : E}
    (hv : ∀ k < N, iteratedFDeriv ℝ k f x = 0) {C : ℝ}
    (hC : ∀ y, ‖iteratedFDeriv ℝ N f y‖ ≤ C)
    (k : ℕ) (hk : k ≤ N) :
    ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ C * ‖y-x‖^(N-k) := by
  have hpos := (norm_nonneg _).trans (hC x)
  induction hk using Nat.decreasingInduction with
  | self => simpa using hC
  | of_succ k hk ih =>
    intro y
    rw [show N-k = N-(k+1)+1 by omega, pow_succ, ← mul_assoc]
    conv_lhs => rw [← sub_zero (iteratedFDeriv ℝ k f y), ← hv k hk]
    refine (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun _ _ ↦ hf.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top k) _) ?_ (by simp) (by simp [dist_eq_norm])
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [norm_fderiv_iteratedFDeriv]
    exact (ih z).trans (by gcongr)

lemma jetGrowth_of_vanish (f : 𝓢(E, F)) {N : ℕ}
    (hv : ∀ k ≤ N, iteratedFDeriv ℝ k f 0 = 0) {r : ℝ} (hr : 0 ≤ r) :
    JetGrowth (fun x ↦ f (r • x)) N (N+1) (schwartzBound (N+1) f * r^(N+1)) := by
  let L : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
  have h x : ‖L x‖ = r * ‖x‖ := by
    change ‖r • x‖ = _
    rw [norm_smul, Real.norm_of_nonneg hr]
  have hL : ‖L‖ ≤ r := L.opNorm_le_bound hr fun x ↦ (h x).le
  let C := schwartzBound (N+1) f
  have hC : 0 ≤ C := apply_nonneg ..
  have hd (y : E) : ‖iteratedFDeriv ℝ (N+1) f y‖ ≤ C := by
    simpa using jetGrowth_schwartz f (N+1) (N+1) le_rfl y
  intro k hk x
  refine (norm_jet_comp_clm (f.smooth ⊤) L k x).trans ?_
  refine (mul_le_mul (norm_jet_le_of_vanish (f.smooth ⊤) (fun i hi ↦ hv i (by omega)) hd k (by omega) _)
    (pow_le_pow_left₀ (norm_nonneg _) hL k) (by positivity) (by positivity)).trans ?_
  rw [sub_zero, h, mul_pow]
  calc
    _ = C * (r^(N+1-k) * r^k) * ‖x‖^(N+1-k) := by ring
    _ ≤ _ := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ N+1)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg x) (show ‖x‖ ≤ 1 + ‖x‖ by simp) _).trans
        (pow_le_pow_right₀ (by simp) (by omega))

variable [FiniteDimensional ℝ E]

lemma exists_small_of_vanish (f : 𝓢(E, F)) {N : ℕ}
    (hv : ∀ k ≤ N, iteratedFDeriv ℝ k f 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : 𝓢(E, F), (⇑f) =ᶠ[𝓝 0] g ∧ schwartzBound N g < ε := by
  let B : F →L[ℝ] ℝ →L[ℝ] F := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let b : 𝓢(E, ℝ) :=
    (cutoffBump E).hasCompactSupport.toSchwartzMap (cutoffBump E).contDiff
  let C := ‖B‖ * 2^N * schwartzBound (N+1) f *
    (2^(N+(N+1)) * schwartzBound (N+(N+1)) b)
  obtain ⟨r, hr, hr', hr''⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ C * r < ε := by
    have ht : Tendsto (fun r ↦ C * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (continuous_id.tendsto (0 : ℝ))).const_mul C
    exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      ((show ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ 1 from nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one)).and
        (ht.eventually (gt_mem_nhds hε)))).exists
  have hs : ContDiff ℝ ∞ (fun x ↦ f (r • x)) :=
    (f.smooth ⊤).comp (contDiff_const.smul contDiff_id)
  let g : 𝓢(E, F) :=
    (cutoffBump E).hasCompactSupport.smul_right.toSchwartzMap
      ((cutoffBump E).contDiff.smul hs)
  have hg : schwartzBound N g ≤ C * r^(N+1) := by
    refine (schwartzBound_bilin B hs (jetGrowth_of_vanish f hv hr.le) b g
      (fun _ ↦ rfl)).trans (le_of_eq ?_)
    unfold C; ring
  let L := Units.mk0 r⁻¹ (by positivity) • ContinuousLinearEquiv.refl ℝ E
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L g, ?_, ?_⟩
  · have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [ht.eventually (cutoffBump E).eventuallyEq_one] with x hx
    change f x = cutoffBump E (L x) • f (r • r⁻¹ • x)
    rw [hx, smul_inv_smul₀ hr.ne']
    exact (one_smul ℝ _).symm
  · have hL x : ‖L.toContinuousLinearMap x‖ = r⁻¹ * ‖x‖ := by
      change ‖r⁻¹ • x‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hr1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr'
    refine (schwartzBound_comp_clm L.toContinuousLinearMap hr1 le_rfl
      (L.toContinuousLinearMap.opNorm_le_bound (by positivity) fun x ↦ (hL x).le)
      (fun x ↦ by rw [hL, one_mul]; exact le_mul_of_one_le_left (norm_nonneg _) hr1)
      g _ rfl N).trans_lt ?_
    rw [one_pow, mul_one]
    refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans_lt ?_
    rw [pow_succ, inv_pow, mul_left_comm, inv_mul_cancel_left₀ (by positivity)]
    exact hr''

open scoped Distributions
open TopologicalSpace
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem depends_on_jet (T : 𝓢(E, F) →L[ℝ] G)
    (hT : ∀ f : 𝓓((⊤ : Opens E), F), 0 ∉ tsupport f → T f.toSchwartzMap = 0) :
    ∃ N : ℕ, ∀ f : 𝓢(E, F), (∀ k ≤ N, iteratedFDeriv ℝ k f 0 = 0) → T f = 0 := by
  obtain ⟨N, C, hC, h⟩ := clm_norm_le_schwartzBound T
  refine ⟨N, fun f hv ↦ ?_⟩
  by_contra hf
  obtain ⟨g, e, hg⟩ := exists_small_of_vanish f hv (by positivity : 0 < ‖T f‖ / C)
  have he : T f = T g := by
    rw [← sub_eq_zero, ← map_sub]
    apply tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp (tendsto_cutoffTest (f-g)))
    refine tendsto_const_nhds.congr fun n ↦ Eq.symm (hT _ ?_)
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [e] with x hx
    simp [hx]
  exact ((h g).trans_lt ((lt_div_iff₀' hC).mp hg)).ne (congrArg norm he.symm)

lemma factor_linear {𝕜 X Y Z : Type*} [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y] [AddCommGroup Z] [Module 𝕜 Z]
    (f : X →ₗ[𝕜] Y) (g : X →ₗ[𝕜] Z) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ L : Y →ₗ[𝕜] Z, ∀ x, g x = L (f x) := by
  let l := f.ker.liftQ g (fun x hx ↦ h x hx)
  obtain ⟨L, hL⟩ := (l.comp f.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨L, fun x ↦ Eq.symm ((DFunLike.congr_fun hL (f.rangeRestrict x)).trans ?_)⟩
  exact congrArg l (f.quotKerEquivRange.symm_apply_apply (f.ker.mkQ x))

theorem point_support_real (T : 𝓢(ℝ, ℂ) →L[ℂ] ℂ)
    (hT : ∀ f : 𝓓((⊤ : Opens ℝ), ℂ), 0 ∉ tsupport f → T f.toSchwartzMap = 0) :
    ∃ N, ∃ c : Fin N → ℂ, ∀ f, T f = ∑ i : Fin N, iteratedDeriv i.val f 0 * c i := by
  obtain ⟨N, hN⟩ := depends_on_jet (T.restrictScalars ℝ) hT
  let J : 𝓢(ℝ, ℂ) →ₗ[ℂ] (Fin (N+1) → ℂ) :=
    { toFun := fun f i ↦ iteratedDeriv i.val f 0
      map_add' := fun f g ↦ funext fun _ ↦
        iteratedDeriv_add (f.smooth _).contDiffAt (g.smooth _).contDiffAt
      map_smul' := fun c f ↦ funext fun _ ↦ iteratedDeriv_const_smul (f.smooth _).contDiffAt c }
  have h f (hf : J f = 0) : T f = 0 := by
    refine hN f fun k hk ↦ norm_eq_zero.mp ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_zero]
    exact congrFun hf ⟨k, by omega⟩
  obtain ⟨L, hL⟩ := factor_linear J T.toLinearMap h
  refine ⟨N+1, fun i ↦ L (Pi.single i 1), fun f ↦ (hL f).trans ?_⟩
  have e : J f = ∑ i, J f i • Pi.single i (1:ℂ) := by
    ext j : 1; simp [Finset.sum_apply, Pi.single_apply]
  rw [e, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact L.map_smul (J f i) _

end OAI.Analysis.Langlands
