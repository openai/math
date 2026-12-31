module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasPhysical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRound
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# From a spectrum to brightness

The integral along each momentum ray giving the brightness corresponding
to a scalar distribution shell. Used in passing from statistical waves to
the gas-stress mean (V.D).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

/-- Radial homogenization of degree `-4`. -/
@[expose] public def radialize (f : V 3 → ℝ) (p : V 3) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ 3 * f (r • p)

public theorem radialize_smul (f : V 3 → ℝ) (p : V 3) {c : ℝ} (hc : 0 < c) :
    radialize f (c • p) = (c ^ 4)⁻¹ * radialize f p := by
  let g (r : ℝ) := r ^ 3 * f (r • p)
  calc
    _ = (c ^ 3)⁻¹ * ∫ r in Ioi (0 : ℝ), g (r * c) := by
      rw [radialize, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      unfold g
      rw [mul_smul, mul_pow]
      field_simp
    _ = _ := by
      rw [integral_comp_mul_right_Ioi g 0 hc, zero_mul, smul_eq_mul]
      change (c ^ 3)⁻¹ * (c⁻¹ * radialize f p) = _
      ring

public theorem radialize_homo (f : V 3 → ℝ) : Homo (-4) (radialize f) := by
  intro c p hc _
  rw [radialize_smul f p hc, zpow_neg, zpow_ofNat]

public theorem radialize_mul (a : ℝ) (f : V 3 → ℝ) (p : V 3) :
    radialize (fun x => a * f x) p = a * radialize f p := by
  rw [radialize, radialize, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => mul_left_comm ..

public theorem radialize_eq_interval {f : V 3 → ℝ} {p : V 3} {R : ℝ}
    (h : ∀ r, R < r → f (r • p) = 0) :
    radialize f p = ∫ r in Icc 0 R, r ^ 3 * f (r • p) := by
  rw [radialize, ← integral_Ici_eq_integral_Ioi]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
    Icc_subset_Ici_self fun r hr => ?_
  rw [h r (lt_of_not_ge fun h => hr.2 ⟨hr.1, h⟩), mul_zero]

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → V 3 → ℝ} {x : X} {p : V 3} {B : ℝ}

omit [NormedSpace ℝ X] in
/-- Under local upper support, a common cutoff for the radial integral. -/
private theorem cutoff_exists (hp : p ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ q, B < ‖q‖ → f y q = 0) :
    ∃ R : ℝ, ∀ᶠ z in 𝓝 (x, p), ∀ r, R < r → f z.1 (r • z.2) = 0 := by
  let d := ‖p‖ / 2
  have dp : 0 < d := half_pos (norm_pos_iff.mpr hp)
  refine ⟨(max B 0) / d, ?_⟩
  filter_upwards [continuousAt_fst.eventually hs,
    continuousAt_snd.norm.eventually (lt_mem_nhds (show d < ‖p‖ from
      half_lt_self (norm_pos_iff.mpr hp)))] with z hz hz'
  intro r hr
  have rp : 0 < r := lt_of_le_of_lt (div_nonneg (le_max_right ..) dp.le) hr
  apply hz
  rw [norm_smul, Real.norm_of_nonneg rp.le]
  exact ((le_max_left ..).trans_lt ((div_lt_iff₀ dp).mp hr)).trans
    (mul_lt_mul_of_pos_left hz' rp)

private theorem joint {n : ℕ∞ω}
    (hf : ∀ q, ContDiffAt ℝ n (Function.uncurry f) (x, q)) (r : ℝ) :
    ContDiffAt ℝ n (fun z : (X × V 3) × ℝ => z.2 ^ 3 * f z.1.1 (z.2 • z.1.2)) ((x, p), r) :=
  (contDiffAt_snd.pow _).mul
    ((hf _).comp (f := fun z => (z.1.1, z.2 • z.1.2)) ((x, p), r)
      (contDiffAt_fst.fst.prodMk (contDiffAt_snd.smul contDiffAt_fst.snd)))

public theorem contDiffAt_radialize {n : ℕ∞ω} (hn : n ≠ ω) (hp : p ≠ 0)
    (hf : ∀ q, ContDiffAt ℝ n (Function.uncurry f) (x, q))
    (hs : ∀ᶠ y in 𝓝 x, ∀ q, B < ‖q‖ → f y q = 0) :
    ContDiffAt ℝ n (fun z : X × V 3 => radialize (f z.1) z.2) (x, p) := by
  obtain ⟨R, hR⟩ := cutoff_exists hp hs
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (hR.mono fun _ hz => radialize_eq_interval hz)
  exact contDiffAt_setIntegral_compact isCompact_Icc (fun _ _ => joint hf _) hn

private theorem fderiv_interval {g : X → ℝ → ℝ} (R : ℝ) (v : X)
    (h : ∀ r, ContDiffAt ℝ 1 (Function.uncurry g) (x, r)) :
    fderiv ℝ (fun z => ∫ r in Icc 0 R, g z r) x v =
      ∫ r in Icc 0 R, fderiv ℝ (fun z => g z r) x v := by
  rw [(hasFDerivAt_setIntegral_compact isCompact_Icc (fun r _ => h r)).fderiv]
  refine ContinuousLinearMap.integral_apply ?_ _
  refine ContinuousOn.integrableOn_compact isCompact_Icc fun r _ => ?_
  have h' : ContDiffAt ℝ 1 (Function.uncurry (fun r z => g z r)) (r, x) :=
    (h r).comp (f := fun z => (z.2, z.1)) (r, x) (contDiffAt_snd.prodMk contDiffAt_fst)
  exact (h'.fderiv (g := fun _ => x) (m := 0) contDiffAt_const (by simp))
    |>.continuousAt |>.continuousWithinAt

private theorem fderiv_slot (r : ℝ) (v : X) (w : V 3)
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x, r • p)) :
    fderiv ℝ (fun z : X × V 3 => r ^ 3 * f z.1 (r • z.2)) (x, p) (v, w) =
      r ^ 3 * fderiv ℝ (Function.uncurry f) (x, r • p) (v, r • w) := by
  have h := (hf.differentiableAt one_ne_zero).hasFDerivAt.comp
    (f := fun z => (z.1, r • z.2)) (x, p)
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_smul r))
  exact DFunLike.congr_fun (h.const_mul (r ^ 3)).fderiv (v, w)

public theorem fderiv_radialize (hp : p ≠ 0)
    (hf : ∀ q, ContDiffAt ℝ 1 (Function.uncurry f) (x, q))
    (hs : ∀ᶠ y in 𝓝 x, ∀ q, B < ‖q‖ → f y q = 0)
    (v : X) (w : V 3) :
    fderiv ℝ (fun z : X × V 3 => radialize (f z.1) z.2) (x, p) (v, w) =
      ∫ r in Ioi (0 : ℝ), r ^ 3 * fderiv ℝ (Function.uncurry f) (x, r • p) (v, r • w) := by
  obtain ⟨R, hR⟩ := cutoff_exists hp hs
  let g (z : X × V 3) (r : ℝ) := r ^ 3 * f z.1 (r • z.2)
  have he : (fun z => radialize (f z.1) z.2) =ᶠ[𝓝 (x, p)] fun z => ∫ r in Icc 0 R, g z r :=
    hR.mono fun _ hz => radialize_eq_interval hz
  rw [he.fderiv_eq, fderiv_interval R _ (fun r => joint hf r)]
  refine Eq.trans (b := ∫ r in Ici (0 : ℝ), fderiv ℝ (fun z => g z r) (x, p) (v, w)) ?_ ?_
  · symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
      Icc_subset_Ici_self fun r hr => ?_
    have hh : (fun z => g z r) =ᶠ[𝓝 (x, p)] 0 := hR.mono fun _ hz =>
      mul_eq_zero_of_right _ (hz r (lt_of_not_ge fun h => hr.2 ⟨hr.1, h⟩))
    rw [hh.fderiv_eq, fderiv_zero]
    rfl
  · rw [integral_Ici_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ => fderiv_slot _ _ _ (hf _)

end

/-- Liouville commutes with radial homogenization. Takes as hypotheses
the ray homogeneities at this point. -/
public theorem liouville_radialize {g : Met} {f : V 4 → V 3 → ℝ} {x : V 4} {p : V 3}
    {B : ℝ} (hp : p ≠ 0)
    (ht : ∀ r : ℝ, 0 < r → tang (g x) (r • p) = tang (g x) p)
    (hv : ∀ r : ℝ, 0 < r → force g x (r • p) = r • force g x p)
    (hf : ∀ q, ContDiffAt ℝ 1 (Function.uncurry f) (x, q))
    (hs : ∀ᶠ y in 𝓝 x, ∀ q, B < ‖q‖ → f y q = 0) :
    liouville g (fun y => radialize (f y)) x p = radialize (liouville g f x) p := by
  refine (fderiv_radialize hp hf hs (tang (g x) p) (force g x p)).trans ?_
  unfold radialize
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [liouville, ht r hr, hv r hr]

/-! ## Stress -/

public theorem continuousAt_radialize {f : V 3 → ℝ} {p : V 3} {B : ℝ}
    (hp : p ≠ 0) (hf : Continuous f) (hs : ∀ q, B < ‖q‖ → f q = 0) :
    ContinuousAt (radialize f) p := by
  have hc : ContDiff ℝ 0 (Function.uncurry (fun _ : ℝ => f)) :=
    contDiff_zero.mpr (hf.comp continuous_snd)
  exact (contDiffAt_radialize (x := (0 : ℝ)) (n := 0) (by simp) hp (fun _ => hc.contDiffAt)
    (Eventually.of_forall fun _ => hs)).continuousAt.comp (f := fun q => (0, q))
      (continuousAt_const.prodMk continuousAt_id)

section

variable {E : Type*} [NormedAddCommGroup E]

/-- A common integrability criterion for integrands on a momentum annulus. -/
public theorem integrable_momentum {f : V 3 → E} {a b : ℝ} (ha : 0 < a)
    (hf : ∀ p, p ≠ 0 → ContinuousAt f p)
    (hs : ∀ p, f p ≠ 0 → ‖p‖ ∈ Icc a b) :
    Integrable f := by
  have hc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p = 0
    · subst p
      refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [continuousAt_id.norm.eventually
        (gt_mem_nhds (show ‖(0 : V 3)‖ < a by simpa using ha))] with p hp
      exact (not_ne_iff.mp fun hn => not_le.mpr hp (hs p hn).1).symm
    · exact hf _ hp
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 b) fun p hp => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hs p hp).2

variable [NormedSpace ℝ E]

private theorem polar_swapped {F : V 3 → E} (hF : Integrable F) :
    (∫ p, F p) = ∫ u, (∫ r in Ioi (0 : ℝ), (r ^ 2) • F (r • u)) ∂roundArea 3 := by
  have h := Round.polar (n := 3)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hF.1)]
  rw [integral_prod_symm (fun z => F (z.1 • z.2)) (h.integrable_comp_of_integrable hF)]
  simp only [Round.integral_radial]

private theorem via_ray {F G : V 3 → E} (hF : Integrable F) (hG : Integrable G)
    (h : ∀ u, rad u = 1 → (∫ r in Ioi (0 : ℝ), (r ^ 2) • F (r • u))
      = ∫ r in Ioi (0 : ℝ), (r ^ 2) • G (r • u)) :
    (∫ p, F p) = ∫ p, G p := by
  rw [polar_swapped hF, polar_swapped hG]
  exact integral_congr_ae (Round.ae_unit.mono h)

private theorem chi_norm {p : V 3} (hp : chi (rad p) ≠ 0) :
    ‖p‖ ∈ Icc ((3/4) / Real.sqrt (↑(3 : ℕ))) (5/4) := by
  refine ⟨(div_le_iff₀' (by positivity)).mpr ((chi_support hp).1.le.trans (rad_le p)),
    (norm_le_rad p).trans (chi_support hp).2.le⟩

variable [CompleteSpace E]

/-- Masked integral against the radialized distribution equals the full
distribution integral, for kernels homogeneous of degree one. Thus the
identity of stresses on taking `K = bare G`. -/
public theorem integral_radialize {f : V 3 → ℝ} {K : V 3 → E} {a b : ℝ} (ha : 0 < a)
    (hf : Continuous f) (hs : ∀ p, f p ≠ 0 → ‖p‖ ∈ Icc a b)
    (hc : ∀ p, p ≠ 0 → ContinuousAt K p)
    (hm : ∀ r : ℝ, 0 < r → ∀ p, p ≠ 0 → K (r • p) = r • K p) :
    (∫ p, radialize f p • (chi (rad p)^2 / mass) • K p) = ∫ p, f p • K p := by
  refine via_ray ?_ ?_ ?_
  · refine integrable_momentum ?_ ?_ (fun p h => chi_norm fun hz => h ?_)
    · positivity
    · intro p hp
      exact (continuousAt_radialize hp hf
        (fun q h => not_ne_iff.mp fun hn => not_le.mpr h (hs q hn).2)).smul
        (((contDiff_chi_rad.continuous.continuousAt.pow _).div_const _).smul (hc _ hp))
    · rw [hz, sq, mul_zero, zero_div, zero_smul, smul_zero]
  · refine integrable_momentum ha (fun p hp => hf.continuousAt.smul (hc p hp))
      fun p h => hs p (fun hz => h (by rw [hz, zero_smul]))
  intro u hu
  have un : u ≠ 0 := rad_pos_iff.mp (by rw [hu]; exact one_pos)
  calc
    _ = ∫ r in Ioi (0 : ℝ), (chi r ^ 2 / r) • ((radialize f u / mass) • K u) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have rp : 0 < r := hr
      rw [hm r rp u un, radialize_smul _ _ rp, rad_smul, abs_of_pos rp, hu, mul_one]
      simp only [smul_smul]
      congr 1
      field_simp [mass_pos.ne']
    _ = radialize f u • K u := by
      rw [integral_smul_const, integral_mass, smul_smul, mul_div_cancel₀ _ mass_pos.ne']
    _ = _ := by
      rw [radialize, ← integral_smul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [hm r hr u un, smul_smul, smul_smul]
      congr 1
      ring

end

public theorem density_radialize {f : V 3 → ℝ} {G : Mat 4 4} {a b : ℝ} (ha : 0 < a)
    (hf : Continuous f) (hs : ∀ p, f p ≠ 0 → ‖p‖ ∈ Icc a b)
    (hc : ∀ p, p ≠ 0 → ContinuousAt (bare G) p)
    (hm : ∀ r : ℝ, 0 < r → ∀ p, p ≠ 0 → bare G (r • p) = r • bare G p) :
    density G (radialize f) = ∫ p, f p • bare G p :=
  integral_radialize ha hf hs hc hm

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
