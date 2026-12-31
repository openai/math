module

public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.LocalTheory
public import OAI.Analysis.VectorCalculus.Complex

/-! # Dependence in the Sobolev local theory

* Uniform stability estimates (including with respect to viscosity
  and nonlinearity coefficient), short-time estimates
* Joint continuity, holomorphic dependence on data
* Compatibility between weights and persistence of higher regularity
* Compatibility under extension of scalars
-/

open OAI.Analysis OAI.Analysis.Fourier.WeightedSobolev HeatKernel
open NormEstimates VectorCalculus Volterra

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set _root_.MeasureTheory Filter Topology

namespace SobolevSolution
open scoped FastNormed FastVector FastLp FastSob

section Dependence

variable {𝕜 : Type} [RCLike 𝕜] {w : Weight}
local notation "X" => HartleySpace w (V 3 𝕜)
local notation "Y" => HartleySpace w (Mat 3 3 𝕜)

variable {ν c : ℝ} {h : ℝ → R3 → V 3 𝕜}

section

open Volterra (Bound cost gain)
local notation "p" => (-1 / 2 : ℝ)

/-! ## Stability

Write both kernels as a heat factor applied to a common kernel, using up
half the available lower bound on viscosity. Then the elementary
Lipschitz estimate for heat evolution does double duty.
-/

variable {ν' a ε B t : ℝ}

theorem free_lip (ha : 0 < a) (hν : a ≤ ν) (hν' : a ≤ ν') (h : |ν - ν'| ≤ ε)
    (ht : 0 ≤ t) (f : X) :
    ‖free ν f t - free ν' f t‖ ≤ ε / a * ‖f‖ := by
  have hε := (abs_nonneg _).trans h
  rcases ht.eq_or_lt with rfl | ht
  · rw [free_zero, free_zero, sub_self, norm_zero]
    positivity
  wlog hle : ν' ≤ ν generalizing ν ν'
  · rw [norm_sub_rev]
    exact this hν' hν (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  have h' := ha.trans_le hν'
  refine (HartleySpace.norm_heat_lipschitz (by positivity)
    (mul_le_mul_of_nonneg_right hle ht.le) f).trans ?_
  rw [← sub_mul, mul_div_mul_right _ _ ht.ne']
  gcongr
  exact (le_abs_self _).trans h

private theorem kernel_factor {s : ℝ} (ha : 0 < a) (hν : a ≤ ν) (hst : s < t) (z : Y × X) :
    kernel ν t s z = free (ν - a) (kernel a t s z) (t - s) := by
  symm
  exact heat_kernel (by ring) (mul_nonneg (sub_nonneg.mpr hν) (sub_pos.mpr hst).le)
    (mul_pos ha (sub_pos.mpr hst)) z

private theorem free_diff {f f' : X} {R : ℝ}
    (ha : 0 < a) (hν : a ≤ ν) (hν' : a ≤ ν') (hd : |ν - ν'| ≤ ε)
    (ht : 0 ≤ t) (hf : ‖f‖ ≤ R * B) (hd' : ‖f - f'‖ ≤ R * ε) :
    ‖free ν f t - free ν' f' t‖ ≤ R * ((B / a + 1) * ε) := by
  have hε := (abs_nonneg _).trans hd
  rw [show R * ((B / a + 1) * ε) = ε / a * (R * B) + R * ε by ring]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (free ν' f t) _).trans (add_le_add ?_ ?_)
  · exact (free_lip ha hν hν' hd ht f).trans (by gcongr)
  · rw [free, free, ← map_sub]
    exact (HartleySpace.norm_heat_le (mul_nonneg (ha.le.trans hν') ht) _).trans hd'

private theorem kernel_diff {z z' : Y × X} {s T L : ℝ}
    (ha : 0 < a) (hν : 2 * a ≤ ν) (hν' : 2 * a ≤ ν') (hd : |ν - ν'| ≤ ε)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hz : ‖z‖ ≤ L * B) (hd' : ‖z - z'‖ ≤ L * ε) :
    ‖kernel ν t s z - kernel ν' t s z'‖ ≤
      kernelCost a T * (t - s) ^ p * (L * ((B / a + 1) * ε)) := by
  have hk := kernelOn (𝕜 := 𝕜) (w := w) ha le_rfl T
  rw [kernel_factor ha (by linarith) hst z, kernel_factor ha (by linarith) hst z',
    ← mul_assoc]
  apply free_diff ha (by linarith) (by linarith) (by rwa [sub_sub_sub_cancel_right])
    (sub_nonneg.mpr hst.le)
  · rw [mul_assoc _ L B]
    exact hk.le hs hst ht hz
  · rw [mul_assoc _ L ε, ← map_sub]
    exact hk.le hs hst ht hd'

variable (𝕜) in
/-- Stability on an arbitrary interval: nearby data and parameters
generate solutions on the same interval, with Lipschitz estimate.
All uniform given bounds for `|c|`, `|c'|`, the drift and the unperturbed
solution, and a lower bound for viscosity. -/
theorem stability (hw : 2 ≤ w.order) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (B : ℝ) (ht : 0 ≤ t) :
    ∃ C > 0, ∀ {ν ν' c c' : ℝ}, a₀ ≤ ν → a₀ ≤ ν' → |c| ≤ B → |c'| ≤ B →
      ∀ {h : ℝ → R3 → V 3 𝕜}, IsDrift w h → Bound 0 t B (liftDrift w h) →
      ∀ {f f' : X}, t < lifespanWithDrift ν c h f → Bound 0 t B (solutionWithDrift ν c h f) →
      ∀ {ε : ℝ}, C * ε ≤ 1 → |ν - ν'| ≤ ε → |c - c'| ≤ ε → ‖f - f'‖ ≤ ε →
      t < lifespanWithDrift ν' c' h f' ∧ Bound 0 t (C * ε)
        (solutionWithDrift ν c h f - solutionWithDrift ν' c' h f') := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ a₀ = 2 * a := ⟨_, half_pos ha₀, by ring⟩
  let M := kernelCost a t
  let L := fluxCost 𝕜 w (B + 1)
  let J := (B + 1) / a + 1
  let R := J + cost M p (t - 0) * (L * J)
  let C := max 1 (gain (M * L) p (t - 0) * R)
  refine ⟨C, one_pos.trans_le (le_max_left ..), ?_⟩
  intro ν ν' c c' hν hν' hc hc' h hdr hd f f' hl hbu ε hδ hdν hdc hdf
  have H := lwpD hw (ha₀.trans_le hν) c hdr
  have H' := lwpD hw (ha₀.trans_le hν') c' hdr
  let u := solutionWithDrift ν c h f
  have hu : SolvesWithDrift ν c h f t u := H.solves hl
  have hε := (abs_nonneg _).trans hdν
  have haa : a ≤ 2 * a := by simpa [two_mul] using ha.le
  have hB := (abs_nonneg _).trans hc
  have hb := (lt_add_one B).le
  have hN := H'.ball le_rfl (hc'.trans hb) (hd.weaken hb)
  have hK := kernelOn (𝕜 := 𝕜) (w := w) ha (haa.trans hν') t
  have hM : 0 ≤ M := hK.nonneg
  have hL : 0 ≤ L := hN.nonneg
  have hJ : 0 ≤ J := by unfold J; positivity
  -- Compute the residual of the reference solution.
  have hfree : Bound 0 t (J * ε) (free ν f - free ν' f') := by
    intro r hr
    rw [← one_mul (J * ε)]
    refine free_diff ha (haa.trans hν) (haa.trans hν') hdν hr.1 ?_ (by simpa using hdf)
    rw [one_mul, ← H.solution_zero f]
    exact (hbu ⟨le_rfl, ht⟩).trans hb
  have hr : Bound 0 t (R * ε)
      (u - Volterra.pic 0 (kernel ν') (flux c' h) (free ν' f') u) := by
    rw [show R * ε = J * ε + cost M p (t - 0) * (L * (J * ε)) by unfold R; ring]
    refine hu.residual (fun _ => H.integrable hu.toTraj)
      (fun _ => H'.integrable hu.toTraj) hfree (fun r hr => ?_)
    refine Volterra.norm_integral_le_cost_of_mem hK.order hr hM (by positivity) ?_
    intro s hs
    have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le.trans hr.2⟩
    have d := (hd hs').trans hb
    have b : ‖u s‖ ≤ B + 1 := (hbu hs').trans hb
    exact kernel_diff ha hν hν' hdν hs.1.le hs.2 hr.2
      (flux_bound (hc.trans hb) d b)
      (flux_lip (hc.trans hb) (hc'.trans hb) d b b hdc (by simpa using hε))
  -- Volterra's `near` amplifies this error by at most `gain`.
  refine (H'.data f').near hK hN hu.toTraj hbu hr ?_ hδ
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hε

/-! ## Small data or short time (unforced) -/

variable (𝕜 w) in
theorem short_bound (hw : 2 ≤ w.order) (ha : 0 < a) :
    ∃ r > 0, ∃ C > 0, ∀ {ν c : ℝ}, a ≤ ν → ∀ (f : X) {t : ℝ},
      0 ≤ t → Real.sqrt t * |c| * ‖f‖ ≤ r →
      t < lifespan ν c f ∧ ‖solution ν c f t‖ ≤ 2 * ‖f‖ ∧
      ‖solution ν c f t - free ν f t‖ ≤ C * Real.sqrt t * |c| * ‖f‖ ^ 2 := by
  have hL := outerCost_nonneg 𝕜 w
  let A := (Real.sqrt a)⁻¹ * (outerCost 𝕜 w + 1)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(1 / 4) / (2 * A), by positivity, 8 * A, by positivity, ?_⟩
  intro ν c hν f t ht hsmall
  have h : ∀ r ∈ Icc 0 t, ∀ s ∈ Ioo 0 r, ∀ x : X,
      ‖kernel ν r s (flux c 0 s x)‖ ≤ A * |c| * (r - s) ^ p * ‖x‖ ^ 2 := by
    intro r _ s hs x
    rw [kernel_flux_zero, smul_neg, norm_neg, ← map_smul]
    have hd := sub_pos.mpr hs.2
    refine (stokes_bound ha hν hd _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hL : ‖HartleySpace.outer x x‖ ≤ (outerCost 𝕜 w + 1) * ‖x‖ * ‖x‖ :=
      (outer_le x x).trans (by gcongr; exact (lt_add_one _).le)
    calc
      _ ≤ (Real.sqrt a)⁻¹ * (r - s) ^ p * (|c| * ((outerCost 𝕜 w + 1) * ‖x‖ * ‖x‖)) := by gcongr
      _ = _ := by unfold A; ring
  have hd := (lwp 𝕜 hw (ha.trans_le hν) c).data f
  have hc : cost (A * |c|) p (t - 0) = 2 * A * Real.sqrt t * |c| := by
    rw [sub_zero, neg_div, Volterra.cost_neg_half]
    ring
  have hs : cost (A * |c|) p (t - 0) * ‖f‖ ≤ 1 / 4 := by
    rw [hc, mul_assoc (2 * A), mul_assoc (2 * A)]
    exact (le_div_iff₀' (by positivity)).mp hsmall
  obtain ⟨hu, hb, hdif⟩ := (kernelOn ha hν t).short (hd.nonlin t) (hd.traj t) ht
    (free_bound (ha.trans_le hν) f t) (by positivity) h hs
  exact ⟨hd.lt_lifespan hu, hb ⟨ht, le_rfl⟩, (hdif ⟨ht, le_rfl⟩).trans_eq (by rw [hc]; ring)⟩

end

/-! ## Joint continuity, lower semicontinuity of life -/

variable {t T : ℝ}

namespace LWP

variable (H : LWP w ν c h)
include H

theorem near (ht : 0 ≤ T) {f : X} (hT : T < lifespanWithDrift ν c h f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (ν, c, f), T < lifespanWithDrift p.1 p.2.1 h p.2.2 ∧
      Volterra.Bound 0 T ε (solutionWithDrift ν c h f - solutionWithDrift p.1 p.2.1 h p.2.2) := by
  obtain ⟨U, hU⟩ := (H.solves hT).bdd
  obtain ⟨D, hD⟩ := (Traj.of_continuousOn
    (H.drift.cont.continuousOn (s := Icc 0 T))).bdd
  obtain ⟨B, hB⟩ := exists_gt (max |c| (max D U))
  rw [max_lt_iff, max_lt_iff] at hB
  obtain ⟨C, hC, hstab⟩ := stability 𝕜 H.order (half_pos H.pos) B ht
  let r := min ε 1 / C
  have hr : 0 < r := by unfold r; positivity
  have hcr : C * r ≤ ε ∧ C * r ≤ 1 :=
    le_min_iff.mp ((le_div_iff₀' hC).mp le_rfl)
  filter_upwards [Metric.ball_mem_nhds (ν, c, f) hr,
    continuous_fst.continuousAt.eventually (le_mem_nhds (half_lt_self H.pos)),
    continuous_snd.fst.abs.continuousAt.eventually (ge_mem_nhds hB.1)] with p hp hpν hpc
  rw [Metric.mem_ball, dist_comm, Prod.dist_eq, Prod.dist_eq] at hp
  simp only [dist_eq_norm, Real.norm_eq_abs, max_lt_iff] at hp
  obtain ⟨hl, hb⟩ := hstab (half_le_self H.pos.le) hpν hB.1.le hpc H.drift
    (hD.weaken hB.2.1.le) hT (hU.weaken hB.2.2.le) hcr.2 hp.1.le hp.2.1.le hp.2.2.le
  exact ⟨hl, hb.weaken hcr.1⟩

theorem eventually_lifespan {f : X} (hT : T < lifespanWithDrift ν c h f) :
    ∀ᶠ p in 𝓝 (ν, c, f), T < lifespanWithDrift p.1 p.2.1 h p.2.2 := by
  rcases le_total 0 T with ht | ht
  · exact (H.near ht hT one_pos).mono fun _ hp => hp.1
  · exact (H.near le_rfl (H.lifespan_pos f) one_pos).mono fun _ hp =>
      lt_of_le_of_lt (EReal.coe_le_coe ht) hp.1

end LWP

/-- Joint continuity in parameters, data and nonnegative time
(and lower semicontinuity of life). -/
theorem LWP.jointly {S : Type*} [TopologicalSpace S] {x : S}
    {ν c t : S → ℝ} {f : S → X}
    (hν : ContinuousAt ν x) (hc : ContinuousAt c x)
    (hf : ContinuousAt f x) (ht : ContinuousAt t x)
    (H : LWP w (ν x) (c x) h)
    (hn : ∀ y, 0 ≤ t y) (hl : t x < lifespanWithDrift (ν x) (c x) h (f x)) :
    (∀ᶠ y in 𝓝 x, t y < lifespanWithDrift (ν y) (c y) h (f y)) ∧
    ContinuousAt (fun y => solutionWithDrift (ν y) (c y) h (f y) (t y)) x := by
  obtain ⟨T, htT, hT⟩ := EReal.exists_between_coe_real hl
  rw [EReal.coe_lt_coe_iff] at htT
  have hmem : ∀ᶠ y in 𝓝 x, t y ∈ Icc 0 T :=
    (ht.eventually (ge_mem_nhds htT)).mono fun y hy => ⟨hn y, hy⟩
  have lim := hν.prodMk_nhds (hc.prodMk_nhds hf)
  refine ⟨?_, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  · filter_upwards [hmem, lim.eventually (H.eventually_lifespan hT)] with y hy hl
    exact lt_of_le_of_lt (EReal.coe_le_coe hy.2) hl
  · have cont := (H.continuous hT (t x) ⟨hn x, htT.le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, hmem⟩)
    filter_upwards [lim.eventually (H.near ((hn x).trans htT.le) hT (half_pos hε)),
      hmem, Metric.tendsto_nhds.mp cont _ (half_pos hε)] with y hp hy he
    apply lt_of_le_of_lt (dist_triangle _ (solutionWithDrift (ν x) (c x) h (f x) (t y)) _)
    rw [dist_eq_norm]
    exact (add_lt_add_of_le_of_lt (hp.2.swap hy) he).trans_eq (add_halves _)

/-! ## Holomorphy in initial data -/

private theorem diff_clm {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] (L : E →L[ℝ] F)
    (hL : ∀ (a : 𝕜) x, L (a • x) = a • L x) :
    Differentiable 𝕜 L :=
  IsBoundedLinearMap.differentiable ⟨⟨map_add L, hL⟩, L.isBoundedLinearMap.bound⟩

theorem flux_diff (hw : 2 ≤ w.order) (t) :
    Differentiable 𝕜 (flux (w := w) c h t) := by
  have hbil := (HartleySpace.outer (𝕜 := 𝕜) (w := w)).isBoundedBilinearMap
  have hd : Differentiable 𝕜 (fun p : X × X => HartleySpace.outer p.1 p.2) :=
    IsBoundedBilinearMap.differentiable
      ⟨hbil.add_left, HartleySpace.outer_smul_left hw, hbil.add_right,
        HartleySpace.outer_smul_right hw, hbil.bound⟩
  let d := liftDrift w h t
  have hb : Differentiable 𝕜 (fun u : X => (u, c • u + HartleySpace.toWeight w d)) :=
    differentiable_id.prodMk ((differentiable_id.const_smul c).add_const _)
  have hc := (hd.comp hb).prodMk (diff_clm (𝕜 := 𝕜) (stretch d) (stretch_smul hw d))
  exact hc

theorem holo (hw : 2 ≤ w.order) (hν : 0 < ν) {h : ℝ → R3 → C3} (hd : IsDrift w h)
    {f : HartleySpace w C3} (ht : 0 ≤ t) (ht' : t < lifespanWithDrift ν c h f) :
    DifferentiableAt ℂ (fun g => solutionWithDrift ν c h g t) f := by
  obtain ⟨B, hB⟩ := exists_gt ‖f‖
  have H := lwpD hw hν c hd
  refine ((Volterra.smooth_selector
    (K := fun _ => kernel ν) (N := fun _ => flux c h)
    (v := free ν) (u := solutionWithDrift ν c h) (C := B)
    (isOpen_lt continuous_norm continuous_const)
    (fun _ _ => kernelOn hν le_rfl t) ?_ (fun g _ => (H.data g).traj t)
    (fun g hg => (free_bound hν g t).weaken (le_of_lt hg)) ?_ ?_
    (fun g _ hs => H.solves (H.maximal hs.choose_spec).1) hB (H.solves ht')).1 t
      ⟨ht, le_rfl⟩).differentiableAt (by simp)
  · intro C hC
    obtain ⟨L, hL⟩ := H.nonlinOn t C hC
    exact ⟨L, fun _ _ => hL⟩
  · intro r s _ hsr _
    apply Differentiable.differentiableOn
    have hv := flux_diff (c := c) (h := h) hw s
    have hk := diff_clm (𝕜 := ℂ) (kernel (𝕜 := ℂ) (w := w) ν r s) (kernel_smul hν hsr)
    have hz := hk.comp hv
    exact hz.comp differentiable_snd
  · intro r hr
    apply Differentiable.differentiableOn
    unfold free HartleySpace.heat
    exact diff_clm _ (HartleySpace.heatTo_smul (mul_nonneg hν.le hr.1) (fun _ => le_rfl))

end Dependence

/-! ## Weights -/

section

variable {𝕜 : Type} [RCLike 𝕜] {w : Weight}
local notation "X" => HartleySpace w (V 3 𝕜)

variable {ν c : ℝ} {h : ℝ → R3 → V 3 𝕜}

namespace LWP

variable (H : LWP w ν c h) {v : Weight}
include H

theorem lower (hv : 2 ≤ v.order) (hle : v ≤ w) : LWP v ν c h :=
  lwpD hv H.pos c (isDrift_toWeight hle H.drift)

private theorem compare (hv : 2 ≤ v.order) (hle : v ≤ w) (f : X) :
    lifespanWithDrift ν c h f ≤ lifespanWithDrift ν c h (HartleySpace.toWeight v f) ∧
    ∀ t : ℝ, 0 ≤ t → t < lifespanWithDrift ν c h f →
      HartleySpace.toWeight v (solutionWithDrift ν c h f t) =
        solutionWithDrift ν c h (HartleySpace.toWeight v f) t := by
  have H' := H.lower hv hle
  have hν := H.pos
  refine (H.data f).compare (H'.data _) (HartleySpace.toWeight v) ?_ ?_
  · intro t ht
    exact (HartleySpace.heat_toWeight hle (by positivity) f).symm
  · intro t s hs hst u
    have hp := mul_pos hν (sub_pos.mpr hst)
    have h1 : HartleySpace.toWeight v (flux c h s u).1 =
      (flux c h s (HartleySpace.toWeight v u)).1 := by
      apply HartleySpace.ext
      intro x
      rw [HartleySpace.coe_toWeight hle, flux_fst H.order H.drift,
        flux_fst hv H'.drift, HartleySpace.coe_toWeight hle]
    have h2 : HartleySpace.toWeight v (flux c h s u).2 =
      (flux c h s (HartleySpace.toWeight v u)).2 := by
      apply HartleySpace.ext
      intro x
      rw [HartleySpace.coe_toWeight hle, flux_snd H.order H.drift,
        flux_snd hv H'.drift, HartleySpace.coe_toWeight hle]
    rw [kernel_apply, kernel_apply, ← h1, ← h2, HartleySpace.stokes_toWeight hle hp,
      HartleySpace.leray_toWeight hle, HartleySpace.heat_toWeight hle hp.le, map_neg, map_add]

theorem lifespan_toWeight (hv : 2 ≤ v.order) (hle : v ≤ w) (f : X) :
    lifespanWithDrift ν c h f ≤ lifespanWithDrift ν c h (HartleySpace.toWeight v f) :=
  (H.compare hv hle f).1

theorem solution_toWeight (hv : 2 ≤ v.order) (hle : v ≤ w)
    {f : X} {t : ℝ} (ht : 0 ≤ t) (ht' : t < lifespanWithDrift ν c h f) :
    HartleySpace.toWeight v (solutionWithDrift ν c h f t) =
      solutionWithDrift ν c h (HartleySpace.toWeight v f) t :=
  (H.compare hv hle f).2 t ht ht'

end LWP

end

section Persistence

variable {𝕜 : Type} [RCLike 𝕜] {ν : ℝ} {h : ℝ → R3 → V 3 𝕜} {k l : ℕ}
local notation "Lo" => Weight.polynomial k
local notation "Hi" => Weight.polynomial l
local notation "X" => HartleySpace Hi (V 3 𝕜)

-- The tame product estimate makes the quadratic term effectively
-- linear in high norms as long as the low norm stays bounded.
private theorem tame (hk : 2 ≤ k) (hkl : k ≤ l)
    {B : ℝ} (hB : 0 ≤ B)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] E →L[ℝ] F) :
    ∃ A ≥ 0, ∀ u : HartleySpace Hi E, ‖HartleySpace.toWeight Lo u‖ ≤
      B → ‖HartleySpace.bilinear L u u‖ ≤ A * ‖u‖ := by
  let C := 2 * HartleySpace.Product.K l
  have hC : 0 ≤ C := mul_nonneg zero_le_two (HartleySpace.Product.K_nn _)
  refine ⟨C * ‖L‖ * (2 * B), by positivity, ?_⟩
  intro u hu
  calc
    _ ≤ C * ‖L‖ * _ := HartleySpace.bilinear_bound (v := Lo) (w := Hi) ⟨hk, hkl, rfl⟩ L u u
    _ ≤ C * ‖L‖ * (‖u‖ * B + B * ‖u‖) := by gcongr
    _ = _ := by ring

private theorem growth (hk : 2 ≤ k) (hkl : k ≤ l)
    (c : ℝ) (hd : IsDrift Hi h)
    {B : ℝ} (hB : 0 ≤ B) (T) :
    ∃ C ≥ 0, ∀ s ∈ Icc 0 T, ∀ u : X, ‖HartleySpace.toWeight Lo u‖ ≤ B →
      ‖flux c h s u‖ ≤ C * (1 + ‖u‖) := by
  obtain ⟨A, hA0, hA⟩ : ∃ A ≥ 0, ∀ u : X, ‖HartleySpace.toWeight Lo u‖ ≤ B →
      ‖HartleySpace.outer u u‖ ≤ A * ‖u‖ := by
    rw [HartleySpace.outer_eq 𝕜]
    exact tame hk hkl hB _
  obtain ⟨H, hH0, hH⟩ := (Traj.of_continuousOn
    (hd.cont.continuousOn (s := Icc 0 T))).bdd_nonneg
  have hL := outerCost_nonneg 𝕜 Hi
  have hK := stretchCost_nonneg 𝕜 Hi
  let C := max (|c| * A + outerCost 𝕜 Hi * H) (stretchCost 𝕜 Hi * H)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro s hs u hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC)
  apply max_le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    let d := HartleySpace.toWeight Hi (liftDrift Hi h s)
    have hd' : ‖d‖ ≤ H := (HartleySpace.norm_toWeight_le (Weight.le_up Hi 1) _).trans (hH hs)
    change ‖HartleySpace.outer u (c • u + d)‖ ≤ _
    rw [map_add, map_smul, add_mul]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hA u hu) (norm_nonneg _)
    · rw [mul_right_comm]
      exact (outer_le ..).trans (by gcongr)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
    exact (stretch_le (liftDrift Hi h s) u).trans (by gcongr; exact hH hs)

/-- Persistence: higher polynomial order does not reduce
the lifespan if data and drift also have that higher order. -/
theorem lifespan_polynomial (hk : 2 ≤ k) (hkl : k ≤ l) (hν : 0 < ν) (c : ℝ)
    (hd : IsDrift Hi h) (f : X) :
    lifespanWithDrift ν c h (HartleySpace.toWeight Lo f) = lifespanWithDrift ν c h f := by
  have H : LWP Hi ν c h := lwpD (w := Hi) (hk.trans hkl) hν c hd
  have hle := Weight.polynomial_mono hkl
  obtain ⟨hl, he⟩ := H.compare (v := Lo) hk hle f
  refine le_antisymm ?_ hl
  by_contra! hlt
  obtain ⟨T, hT, hT'⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨B, hB0, hB⟩ := ((H.lower (v := Lo) hk hle).solves hT').toTraj.bdd_nonneg
  obtain ⟨C, hC0, hC⟩ := growth hk hkl c hd hB0 T
  have d := H.data f
  obtain ⟨M, p, hK⟩ := d.kernel T
  obtain ⟨u, hu⟩ := hK.exists_growth_along (d.nonlin T) (d.traj T) hC0 (by
    intro s hs v hv
    have hm := Ico_subset_Icc_self hs
    apply hC _ hm
    obtain ⟨lt, eq⟩ := H.maximal hv
    rw [eq ⟨hs.1, le_rfl⟩, he s hs.1 lt]
    exact hB hm)
  exact hT.not_ge hu.le_lifespan

end Persistence

/-! ## Change of scalars -/

variable {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜']

/-- A norm-preserving extension of scalars. -/
structure IsExt (ι : 𝕜 →L[ℝ] 𝕜') : Prop where
  norm (x) : ‖ι x‖ = ‖x‖
  mul (x y) : ι (x * y) = ι x * ι y
  real (x : ℝ) : ι x = x

theorem real_ext : IsExt (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜) where
  norm := RCLike.norm_ofReal
  mul := RCLike.ofReal_mul
  real _ := rfl

theorem complex_ext (𝕜 : Type) [RCLike 𝕜] : IsExt (RCLike.map 𝕜 ℂ) where
  norm := RCLike.norm_to_complex
  mul _ _ := by apply Complex.ext <;> simp
  real _ := by simp

namespace IsExt

variable {ι : 𝕜 →L[ℝ] 𝕜'} (hι : IsExt ι)
include hι

theorem norm_vec (x : V 3 𝕜) : ‖mapVec ι x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, hι.norm]

theorem dot_vec (x y : V 3 𝕜) :
    ι (dot x y) = dot (mapVec ι x) (mapVec ι y) := by
  simp [dot, map_sum, hι.mul]

theorem smul_vec (c : 𝕜) (x : V 3 𝕜) :
    mapVec ι (c • x) = ι c • mapVec ι x := by
  ext i
  rw [mapVec_apply, PiLp.smul_apply, PiLp.smul_apply, mapVec_apply]
  exact hι.mul ..

theorem ofReal_vec (x : R3) :
    mapVec ι (ofRealVec 𝕜 x) = ofRealVec 𝕜' x := by
  ext; simp [hι.real]

theorem mat_vec (A : Mat 3 3 𝕜) (x : V 3 𝕜) :
    mapVec ι (A x) = mapMat ι A (mapVec ι x) := by
  ext i
  rw [mapVec_apply, mat_apply, mat_apply]
  simp [hι.mul]

theorem outer_vec (x y : V 3 𝕜) :
    mapMat ι (outer x y) = outer (mapVec ι x) (mapVec ι y) := by
  apply mat_ext
  simp [hι.mul]

theorem jacobian_vec {g : R3 → V 3 𝕜} (hg : Differentiable ℝ g)
    (x : R3) (y : V 3 𝕜) :
    mapVec ι (transp (jacobian g x) y) =
      transp (jacobian (fun x => mapVec ι (g x)) x) (mapVec ι y) := by
  ext i
  rw [mapVec_apply, jacobian_coord, jacobian_coord, hι.dot_vec, partialDeriv, partialDeriv,
    show (fun x => mapVec ι (g x)) = _ from (Function.comp_def (mapVec ι) g).symm,
    ((mapVec ι).hasFDerivAt.comp x (hg x).hasFDerivAt).fderiv]
  rfl

theorem leray_vec (ξ : R3) (x : V 3 𝕜) :
    mapVec ι (leraySymbol 𝕜 ξ x) = leraySymbol 𝕜' ξ (mapVec ι x) := by
  simp only [leraySymbol_apply, map_sub, hι.smul_vec, hι.dot_vec, hι.ofReal_vec,
    ← RCLike.ofReal_pow, ← RCLike.ofReal_inv, hι.real]

theorem stokes_vec (t) (ξ : R3) (A : Mat 3 3 𝕜) :
    mapVec ι (stokesSymbol 𝕜 t ξ A) = stokesSymbol 𝕜' t ξ (mapMat ι A) := by
  rw [stokesSymbol_apply, stokesSymbol_apply, map_smul, hι.leray_vec, map_smul,
    hι.mat_vec, hι.ofReal_vec]

end IsExt

variable {ι : 𝕜 →L[ℝ] 𝕜'} {w : Weight}

local notation "X" => HartleySpace w (V 3 𝕜)
local notation "mapV" => HartleySpace.map (mapVec ι)

theorem heat_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (u : HartleySpace w E) {t} (ht : 0 ≤ t) :
    HartleySpace.map L (HartleySpace.heat t u) = HartleySpace.heat t (HartleySpace.map L u) :=
  ((u.hasHart.heat ht).map L).eq ((u.hasHart.map L).heat ht) fun _ => map_smul ..

namespace IsExt

variable (hι : IsExt ι)
include hι

theorem norm_hartleySpace (u : X) : ‖mapV u‖ = ‖u‖ := by
  rw [(u.hasHart.map (mapVec ι)).norm_eq, u.hasHart.norm_eq]
  refine congrArg _ (eLpNorm_congr_norm_ae
    (u.hasHart.map (mapVec ι)).memLp.aestronglyMeasurable
    u.hasHart.memLp.aestronglyMeasurable (.of_forall fun _ => ?_))
  rw [norm_smul, norm_smul, hι.norm_vec]

theorem leray_map (u : X) :
    mapV (HartleySpace.leray u) = HartleySpace.leray (mapV u) :=
  (u.hasHart.leray.map (mapVec ι)).eq (u.hasHart.map _).leray fun _ => hι.leray_vec ..

theorem stokes_map (u : HartleySpace w (Mat 3 3 𝕜)) {t} (ht : 0 < t) :
    mapV (HartleySpace.stokes t u) = HartleySpace.stokes t (HartleySpace.map (mapMat ι) u) :=
  ((u.hasHart.stokes ht).map (mapVec ι)).eq ((u.hasHart.map _).stokes ht) fun _ => hι.stokes_vec ..

theorem compare (hw : 2 ≤ w.order) {ν : ℝ} (hν : 0 < ν) (c : ℝ)
    {h : ℝ → R3 → V 3 𝕜} (hd : IsDrift w h) (f : X) :
    let h' := fun t x => mapVec ι (h t x)
    lifespanWithDrift ν c h f = lifespanWithDrift ν c h' (mapV f) ∧
    ∀ t : ℝ, 0 ≤ t → t < lifespanWithDrift ν c h f →
      mapV (solutionWithDrift ν c h f t) = solutionWithDrift ν c h' (mapV f) t := by
  intro h'
  have hd' : IsDrift w h' := isDrift_map hw hd _
  have he (t s : ℝ) (_ : 0 < s) (hst : s < t) (u : X) :
      mapV (kernel ν t s (flux c h s u)) =
        kernel ν t s (flux c h' s (mapV u)) := by
    have hg : Differentiable ℝ (h s) := by
      rw [← funext (hd.eq s)]
      exact (contDiffD hw _).differentiable one_ne_zero
    have h1 : HartleySpace.map (mapMat ι) (flux c h s u).1 = (flux c h' s (mapV u)).1 := by
      apply HartleySpace.ext
      intro x
      rw [HartleySpace.map_apply hw, flux_fst hw hd, flux_fst hw hd', HartleySpace.map_apply hw,
        hι.outer_vec, map_add, map_smul]
    have h2 : mapV (flux c h s u).2 = (flux c h' s (mapV u)).2 := by
      apply HartleySpace.ext
      intro x
      rw [HartleySpace.map_apply hw, flux_snd hw hd, flux_snd hw hd', HartleySpace.map_apply hw,
        hι.jacobian_vec hg]
    have hp := mul_pos hν (sub_pos.mpr hst)
    rw [kernel_apply, kernel_apply, map_neg, map_add, hι.stokes_map _ hp,
      heat_map _ _ hp.le, hι.leray_map, h1, h2]
  have d := (lwpD hw hν c hd).data f
  have d' := (lwpD hw hν c hd').data (mapV f)
  obtain ⟨hl, hs⟩ := d.compare d' mapV (fun _ ht => heat_map _ _ (mul_nonneg hν.le ht)) he
  refine ⟨le_antisymm hl ?_, hs⟩
  by_contra! hlt
  obtain ⟨T, hT, hT'⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨B, hB⟩ := (d'.solves hT').bdd
  refine hT.not_ge (d.continue_of_bound B ?_).le
  intro t ht ht'
  rw [← hι.norm_hartleySpace, hs t ht.1 ht']
  exact hB (Ico_subset_Icc_self ht)

theorem unforced (hw : 2 ≤ w.order) {ν : ℝ} (hν : 0 < ν) (c : ℝ) (f : X) :
    lifespan ν c f = lifespan ν c (mapV f) ∧
    ∀ t : ℝ, 0 ≤ t → t < lifespan ν c f → mapV (solution ν c f t) = solution ν c (mapV f) t := by
  simpa only [Pi.zero_apply, map_zero] using! hι.compare hw hν c (isDrift_zero ..) f

end IsExt

/-! ### In particular: extending from ℝ -/

variable (𝕜) {ν c : ℝ} {h : ℝ → R3 → R3}

theorem lifespan_ofReal (hw : 2 ≤ w.order) (hν : 0 < ν)
    (c : ℝ) (hd : IsDrift w h) (f : HartleySpace w R3) :
    lifespanWithDrift ν c (extendDrift 𝕜 h)
      (HartleySpace.map (ofRealVec 𝕜) f) = lifespanWithDrift ν c h f :=
  ((real_ext (𝕜 := 𝕜)).compare hw hν c hd f).1.symm

theorem solution_ofReal (hw : 2 ≤ w.order) (hν : 0 < ν) (hd : IsDrift w h)
    {f : HartleySpace w R3} {t : ℝ} (ht : 0 ≤ t) (ht' : t < lifespanWithDrift ν c h f) :
    solutionWithDrift ν c (extendDrift 𝕜 h) (HartleySpace.map (ofRealVec 𝕜) f) t =
      HartleySpace.map (ofRealVec 𝕜) (solutionWithDrift ν c h f t) :=
  (((real_ext (𝕜 := 𝕜)).compare hw hν c hd f).2 t ht ht').symm

end SobolevSolution

end

end OAI.MathematicalPhysics.NavierStokes
