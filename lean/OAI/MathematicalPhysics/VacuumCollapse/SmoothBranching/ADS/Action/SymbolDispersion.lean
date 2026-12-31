module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomSymbols
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolSpectral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.RootAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIDispBasic
import Mathlib.LinearAlgebra.Trace

/-!
# Spectral dispersion, action pencil and screen reading

Three related calculations:

* In the empty cylinder case, the stationary PDO principal multipliers
  obtained from the joint functional calculus. Transition from the
  spatial-frequency gauge to punctured spacetime-frequency gauge.
* Conic geometry for the perturbed half-wave roots, and compact-symbol
  properties of the perturbed pencil.
* Given the reduction identities, a direct proof of the current and screen
  identities. Compress the variation of the reduction identity
  `KU=V symPi` to the characteristic bundle; vary the temporal
  frequency and separately the solder. For the latter one uses the
  variation of the characteristic root as a function of the metric.
  In particular, a change of scale on the time column gives a clock-normalized
  positive form (up to sign); a finite-dimensional pencil identity
  then identifies the screen norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix
open Micro

namespace Disperse

section wave

variable [JointAPI] [SpectralAPI] [MonoAPI]

omit [JointAPI] [SpectralAPI] [MonoAPI] in
lemma wave_smul (m : ℝ) (f : Sense → ℝ → ℂ) (ζ : V 4) {r : ℝ} (hr : 0 < r) :
    waveMat (waveHom m f) (r • ζ) = r ^ m • waveMat (waveHom m f) ζ := by
  ext i j
  simp only [waveMat, senseDiag, Matrix.smul_apply, diagonal_apply]
  split
  · change waveHom m f i.1 (-(r * ζ 0)) (rad (r • space ζ)) =
      r ^ m • waveHom m f i.1 (-ζ 0) (rad (space ζ))
    rw [rad_smul, abs_of_pos hr]
    simp only [waveHom, mul_pos_iff_of_pos_left hr]
    split
    · rename_i h
      rw [Real.mul_rpow hr.le h.le, ← mul_neg, mul_div_mul_left _ _ hr.ne', smul_smul]
    · exact (smul_zero _).symm
  · exact (smul_zero _).symm

lemma fixed (m : ℝ) {g : Sense → ℝ → ℝ → ℂ}
    (h : ∀ s, ContDiff ℝ ∞ (fun z : ℝ × ℝ => g s z.1 z.2))
    (hs : ∃ C : ℝ, ∀ s x y, C < |x| → g s x y = 0) :
    MonoWave m (csp (fun s k n => (n : ℝ) ^ m • g s (tau k / n) (n : ℝ)⁻¹))
      (waveMat (waveHom m (fun s x => g s x 0))) := by
  have hc (s : Sense) (n : ℕ) :
      Continuous (fun t => (n : ℝ) ^ m • g s (t / n) (n : ℝ)⁻¹) :=
    ((h s).continuous.comp ((continuous_id.div_const _).prodMk continuous_const)).const_smul _
  have sp (r : ℝ) (ζ : V 4) : space (r • ζ) = r • space ζ := rfl
  constructor
  · refine Mono.of_principal ?_ (waveCal_fixed m h hs).main
      (fun _ ζ _ _ => wave_smul _ _ ζ)
    joint_norm
    exact coherent_cjoint _ (fun s _ _ => hc s _)
  · refine Mono.of_principal ?_ (waveCal_fixed m h hs).tt ?_
    · joint_norm
      exact coherent_cjoint _ (fun s _ _ => continuous_const.mul (hc s _))
    · intro p ζ _ r hr
      simp only [emptySym, sp, ttMat_smul _ hr, wave_smul _ _ _ hr, Matrix.mul_smul]
  · intro t
    refine Mono.of_principal ?_ ((waveCal_fixed m h hs).hel t) ?_
    · joint_norm
      exact coherent_cjoint _ (fun s _ _ => continuous_const.mul (hc s _))
    · intro p ζ _ r hr
      simp only [emptySym, sp, helMat_smul _ _ hr, wave_smul _ _ _ hr, Matrix.mul_smul]

end wave

section spectrum

variable [MonoAPI]

lemma transfer {m : ℝ} {T U : PerOp WaveIx WaveIx}
    {a b : V 4 → Matrix WaveIx WaveIx ℂ} (h : MonoWave m T a)
    (he : ∀ [Period], T = U) (ha : ∀ ζ, ζ ≠ 0 → a ζ = b ζ) :
    MonoWave m U b := by
  have et : @T = @U := by funext; exact he
  subst U
  exact ⟨h.main.congr he (fun _ => ha),
    h.tt.congr (by intros; rfl) (fun _ ζ hz => congrArg _ (ha ζ hz)), fun s =>
    (h.hel s).congr (by intros; rfl) (fun _ ζ hz => congrArg _ (ha ζ hz))⟩

variable [JointAPI] [BaseAPI]

lemma sense : Mono 0 senseOp (fun _ _ _ => senseDiag fun s => s.val) := by
  refine (Mono.mmul (senseDiag fun s => s.val)).congr ?_ (fun _ _ _ => rfl)
  intro
  rw [senseOp, csp_eq, cjoint_right (fun s _ _ => s.val)]
  apply MatOp.ext
  rintro ⟨k, j⟩ ⟨l, i⟩
  rw [MatOp.mmul_get, MatOp.diag_get]
  classical
  by_cases h : j = i <;> simp [unit_apply, senseDiag, h]

end spectrum

/-! ### Smooth cutoff profile -/

variable {a b : ℝ}

/-- The scalar cone profile, used here and also for multipliers in
the reconstruction formula. -/
public lemma cone_profile_smooth (ha : 0 < a) (hab : a < b) (s : Sense) :
    ContDiff ℝ ∞ (fun t => coneSwitch a b s t 1) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  by_cases h : s.val * t - 1 = 0
  · refine contDiffAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun x => |s.val * x - 1|) t :=
      ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).abs
    have ht : |s.val * t - 1| < a * 1 := by simpa [h]
    exact (hc.eventually (eventually_lt_nhds ht)).mono fun _ hx =>
      coneSwitch_one hab zero_lt_one hx.le
  simp only [coneSwitch, ite_eq_left zero_lt_one, mul_one]
  have hc : ContDiffAt ℝ ∞ (fun x => |s.val * x - 1|) t := by
    simp_rw [← Real.sqrt_sq_eq_abs]
    exact ((((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).pow 2).sqrt
      (pow_ne_zero _ h))
  exact Real.smoothTransition.contDiff.comp_contDiffAt _ ((contDiffAt_const.sub hc).div_const _)

public lemma cone_profile_zero (hab : a < b) (hb : b < 1) (s : Sense)
    {t : ℝ} (ht : 2 < |t|) : coneSwitch a b s t 1 = 0 := by
  apply coneSwitch_zero hab
  rw [mul_one]
  apply le_trans _ (abs_sub_abs_le_abs_sub (s.val * t) 1)
  rw [abs_mul, Sense.abs_val, one_mul, abs_one]
  linarith

public lemma cone_profile_proj (a b : ℝ) (s : Sense) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    coneSwitch a b s (t/r) 1 = coneSwitch a b s t r := by
  rw [coneSwitch, coneSwitch, ite_eq_left hr, ite_eq_left zero_lt_one, ← mul_div_assoc,
    div_sub_one hr.ne', abs_div, abs_of_pos hr, mul_one, mul_one,
    sub_div' hr.ne', div_div, mul_comm r]

public lemma weighted_cone [MonoAPI] [SpectralAPI] [JointAPI] (m : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    MonoWave m (csp (fun s k n =>
      ((n : ℝ) ^ m) • (coneSwitch a b s (tau k) n : ℂ)))
        (fun ζ => rad (space ζ) ^ m • coneDiag a b ζ) := by
  let g (s : Sense) (t _ : ℝ) : ℂ := coneSwitch a b s t 1
  refine transfer (fixed m (g := g) ?_ ?_) ?_ ?_
  · intro s
    exact Complex.ofRealCLM.contDiff.comp
      ((cone_profile_smooth ha hab s).comp contDiff_fst)
  · exact ⟨2, fun s t _ ht => Complex.ofReal_eq_zero.mpr (cone_profile_zero hab hb s ht)⟩
  · intro
    rw [csp_eq, csp_eq]
    refine cjoint_congr (fun s k j l _ => ?_)
    unfold g; rw [cone_profile_proj _ _ _ _ (waveFreq_pos j l)]
  · intro ζ _
    ext i j
    simp only [waveMat, senseDiag, coneDiag, Matrix.smul_apply, diagonal_apply]
    split
    · change waveHom _ _ _ _ (rad (space ζ)) = _
      rw [waveHom]
      split
      · rename_i hr; unfold g; rw [cone_profile_proj _ _ _ _ hr]
      · rename_i hr; rw [coneSwitch, ite_eq_right hr, Complex.ofReal_zero, smul_zero]
    · rw [smul_zero]

lemma cone [MonoAPI] [SpectralAPI] [JointAPI]
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    MonoWave 0 (coneBump a b) (coneDiag a b) := by
  simpa only [Real.rpow_zero, one_smul] using! weighted_cone 0 ha hab hb

end Disperse

public theorem monoSpectralProof [MonoAPI] [BaseAPI] [SpectralAPI] [JointAPI]
    [ConeAPI] [DispersionAPI] : MonoSpectral where
  fixed := Disperse.fixed
  cone := Disperse.cone
  pole := Disperse.cone (by norm_num) (by norm_num) (by norm_num)
  sense := Disperse.sense
  op_d := by
    have h : Mono 1 opD (fun _ _ => freeDiag) :=
      ⟨station_opD, principal_opD, compact_freeDiag⟩
    refine h.congr (by intros; rfl) (fun _ ζ _ => ?_)
    simp only [symPi, transpose_one, Matrix.one_mul, Matrix.mul_one, dPi_eta, freeDiag]

/-! ## Geometry of the dispersion -/

namespace Disperse
open Action.Extensions

open WGeo.Ray

variable {ζ : V 4} {g : Mat 4 4} {s : Sense}

/-- Reading a real component of a smooth homogeneous diagonal symbol. -/
lemma scalar {d : Sense → V 4 → ℝ} {m : ℝ}
    (h : CompactSym (I := WaveIx) m (fun _ _ ζ => diagonal (fun k => (d k.1 ζ : ℂ))))
    (hn : ζ ≠ 0) (s : Sense) :
    ContDiffAt ℝ ∞ (d s) ζ ∧ ∀ {r : ℝ}, 0 < r → d s (r • ζ) = r^m * d s ζ := by
  obtain ⟨q⟩ := (inferInstance : Nonempty S3)
  obtain ⟨hc, hh⟩ := Eventually.self_of_nhds h q ζ hn
  let i : WaveIx := (s,0,0)
  constructor
  · have hs := (hc.zee_elem i i).comp ζ
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    simp only [Function.comp_def, diagonal_apply_eq] at hs
    exact Complex.reCLM.contDiff.comp_contDiffAt ζ hs
  · intro r hr
    have he := congrArg (fun M => M i i) (hh r hr)
    apply Complex.ofReal_injective
    simp only [diagonal_apply_eq, Matrix.smul_apply] at he
    rw [Complex.ofReal_mul]
    exact he

abbrev free (s : Sense) (ζ : V 4) := freeDisp s (-ζ 0) (rad (space ζ))

abbrev sw (s : Sense) (ζ : V 4) := coneSwitch 0.82 0.91 s (-ζ 0) (rad (space ζ))

lemma dp (g : Mat 4 4) (s ζ) : dPi g s ζ =
    free s ζ - sw s ζ ^ 2 * (hroot g s (space ζ) - rad (space ζ)) := rfl

lemma axis (g : Mat 4 4) (s : Sense) (hz : space ζ = 0) :
    dPi g s ζ = s.val * (-ζ 0) := by
  rw [dp, free, hz, hroot_zero, rad_zero, sub_zero, mul_zero, sub_zero, freeDisp]
  simp only [mul_zero, sub_zero]

lemma scale [ConeAPI] (g : Mat 4 4) (s : Sense) (ζ : V 4) {r : ℝ} (hr : 0 < r) :
    dPi g s (r • ζ) = r * dPi g s ζ := by
  by_cases hz : ζ = 0
  · subst ζ
    rw [smul_zero, axis _ _ rfl, Pi.zero_apply, neg_zero, mul_zero, mul_zero]
  have h₁ := (scalar (d := free) compact_freeDiag hz s).2 hr
  have h₂ := (scalar (d := sw) (compact_coneDiag (by norm_num) (by norm_num)
    (by norm_num)) hz s).2 hr
  rw [dp, dp, h₁, h₂, Real.rpow_zero, Real.rpow_one, one_mul,
    show space (r • ζ) = r • space ζ from rfl, rad_smul, abs_of_pos hr,
    hroot_smul _ _ hr.le, ← mul_sub, mul_left_comm _ r, ← mul_sub]

lemma smooth [ConeAPI] (hg : RootOpen g) (s : Sense) (ζ : V 4) (hn : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Mat 4 4 × V 4 => dPi x.1 s x.2) (g,ζ) := by
  simp only [dp]
  have h₁ := (scalar (d := free) compact_freeDiag hn s).1
  apply (h₁.comp (g,ζ) contDiffAt_snd).sub
  have hs : ContDiffAt ℝ ∞ (fun x : Mat 4 4 × V 4 => space x.2) (g,ζ) :=
    cd_space contDiffAt_snd
  by_cases hz : space ζ = 0
  · have hz₀ : ζ 0 ≠ 0 := fun h =>
      hn (by rw [← vecT_space ζ, hz, h, vecT_zero_zero])
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    have hrad := continuous_rad.continuousAt.comp hs.continuousAt
    have hc := (continuousAt_const (y := (0.91 : ℝ))).mul hrad
    have hd := ((continuousAt_const (y := s.val) |>.mul ((continuous_apply 0).comp
      continuous_snd).continuousAt.neg).sub hrad).abs
    have ht : 0.91 * rad (space ζ) < |s.val * (-ζ 0) - rad (space ζ)| := by
      rw [hz, rad_zero, mul_zero, sub_zero, abs_mul, abs_neg, Sense.abs_val, one_mul]
      exact abs_pos.mpr hz₀
    filter_upwards [hc.eventually_lt hd ht] with x hx
    rw [sw, coneSwitch_zero (by norm_num) ?_, zero_pow (by decide), zero_mul]
    exact hx.le
  have h₂ := (scalar (d := sw) (compact_coneDiag (by norm_num) (by norm_num)
    (by norm_num)) hn s).1
  exact ((h₂.comp (g,ζ) contDiffAt_snd).pow _).mul
    ((RootOpen.cd_hroot hg s contDiffAt_fst hs hz).sub
      ((contDiffAt_rad hz).comp (f := fun x => space x.2) (g,ζ) hs))

lemma flat (g : Mat 4 4) (s : Sense) (ζ : V 4) (h : |ζ 0| ≤ ‖ζ‖/50) :
    dPi g s ζ = free s ζ := by
  have hrad := rad_nonneg (space ζ)
  have hnorm : ‖ζ‖ ≤ |ζ 0| + rad (space ζ) := by
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (abs_nonneg _) hrad)).mpr ?_
    intro i
    cases i using Fin.cases with
    | zero => exact le_add_of_nonneg_right hrad
    | succ i =>
      exact ((norm_le_pi_norm (space ζ) i).trans (norm_le_rad _)).trans
        (le_add_of_nonneg_left (abs_nonneg _))
  have hf : sw s ζ = 0 := by
    apply coneSwitch_zero (by norm_num)
    have ht := le_abs_self (s.val * (-ζ 0))
    rw [abs_mul, abs_neg, Sense.abs_val, one_mul] at ht
    apply le_trans _ (neg_le_abs _)
    linarith only [hrad, h, hnorm, ht]
  rw [dp, hf, zero_pow (by decide), zero_mul, sub_zero]

lemma dp_cone (g : Mat 4 4) (s : Sense) (ζ : V 4)
    (h : |s.val * (-ζ 0) - rad (space ζ)| ≤ 0.82 * rad (space ζ)) :
    dPi g s ζ = s.val * (-ζ 0) - hroot g s (space ζ) := by
  by_cases hz : space ζ = 0
  · rw [axis _ _ hz, hz, hroot_zero, sub_zero]
  have hr := rad_pos_iff.mpr hz
  have hd := freeDisp_cone (h.trans (mul_le_mul_of_nonneg_right (by norm_num) hr.le))
  rw [dp, free, hd, sw, coneSwitch_one (by norm_num) hr h, one_pow, one_mul]
  ring

def Close (g : Mat 4 4) :=
  ∀ (s : Sense) (ξ : V 3), |hroot g s ξ - rad ξ| ≤ 0.0001 * rad ξ

lemma zero (hg : Close g) (s : Sense) (ζ : V 4) :
    dPi g s ζ = 0 ↔ ζ = rootCov g s (space ζ) := by
  have hr := rad_nonneg (space ζ)
  have hc : |hroot g s (space ζ) - rad (space ζ)| ≤ 0.82 * rad (space ζ) :=
    (hg s _).trans (mul_le_mul_of_nonneg_right (by norm_num) hr)
  have hrt : ζ = rootCov g s (space ζ) ↔ s.val * (-ζ 0) = hroot g s (space ζ) := by
    rw [rootCov]
    constructor
    · intro h
      have he := congrFun h 0
      rw [vecT_zero] at he
      rw [he, neg_neg, ← mul_assoc, ← sq, val_sq, one_mul]
    · intro h
      rw [← h, ← mul_assoc, ← sq, val_sq, one_mul, neg_neg, vecT_space]
  rw [hrt]
  constructor
  · intro h
    have hf : |free s ζ| ≤ 0.82 * rad (space ζ) := by
      rw [dp, sub_eq_zero] at h
      rw [h, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀
        (coneSwitch_nonneg ..) (coneSwitch_le_one ..))).trans hc
    have ht : |-ζ 0| ≤ 3 * rad (space ζ) := by
      refine (abs_le_freeDisp (s := s) hr).trans ((add_le_add hf le_rfl).trans ?_)
      linarith only [hr]
    rw [free, freeDisp_eq ht] at hf
    rwa [dp_cone _ _ _ hf, sub_eq_zero] at h
  · intro h
    rw [← h] at hc
    rw [dp_cone _ _ _ hc, h, sub_self]

lemma close : ∀ᶠ g in 𝓝 ESU.eta, Close g := by
  unfold Close
  apply eventually_all.mpr
  intro s
  have h : ∀ᶠ g in 𝓝 ESU.eta, ∀ ξ ∈ {ξ : V 3 | rad ξ = 1},
      |hroot g s ξ - 1| < 0.0001 := by
    apply (isCompact_rad_eq _).eventually_forall_of_forall_eventually
    intro ξ (hx : rad ξ = 1)
    have hn : ξ ≠ 0 := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
    have hc : ContDiffAt ℝ ∞ (fun x : Mat 4 4 × V 3 => hroot x.1 s x.2) (ESU.eta, ξ) :=
      RootOpen.cd_hroot (A := Prod.fst) (x := (ESU.eta, ξ)) eta_reg.base s
        contDiffAt_fst contDiffAt_snd hn
    have hh : |hroot ESU.eta s ξ - 1| < 0.0001 := by rw [hroot_eta, hx]; norm_num
    exact (hc.continuousAt.sub continuousAt_const).abs.eventually (gt_mem_nhds hh)
  filter_upwards [h] with g hg
  intro ξ
  by_cases hn : ξ = 0
  · rw [hn, hroot_zero, rad_zero, sub_zero, abs_zero, mul_zero]
  have hp := rad_nonneg ξ
  have ht := mul_le_mul_of_nonneg_left (hg _ (rad_dir hn)).le hp
  rwa [← abs_of_nonneg hp, ← abs_mul, abs_of_nonneg hp, mul_sub, mul_one,
    ← hroot_smul _ _ hp, rad_smul_dir, mul_comm _ (0.0001 : ℝ)] at ht

lemma rotate (R : Mat 3 3) (B : Mat 4 4) (ho : Bᵀ * B = 1)
    (hv : ∀ t ξ, B *ᵥ vecT t ξ = vecT t (R *ᵥ ξ)) (g s ζ) :
    dPi (B * g * Bᵀ) s (B *ᵥ ζ) = dPi g s ζ := by
  have hz : space (B *ᵥ ζ) = R *ᵥ space ζ := by
    rw [← vecT_space ζ, hv, space_vecT, space_vecT]
  have hr (ξ) : rad (R *ᵥ ξ) = rad ξ := by
    have h := rot_dot _ ho (vecT 0 ξ) (vecT 0 ξ)
    simp only [hv, dot_vecT, zero_mul, zero_add, space_vecT] at h
    exact congrArg Real.sqrt h
  simp only [dPi, rot_time _ _ hv, hz, hroot_rot _ _ ho hv, hr]

lemma turn (g s ζ) : dPi g (-s) (-ζ) = dPi g s ζ := by
  simp only [dPi, Pi.neg_apply, show space (-ζ) = -space ζ from rfl,
    rad_neg, hroot_neg, freeDisp, coneSwitch, abs_neg, Sense.val_neg, neg_mul_neg]

end Disperse

open WGeo.Ray

public theorem dispersionProof [ConeAPI] : DispersionAPI where
  dPi_cone := Disperse.dp_cone
  dPi_flat := Disperse.flat
  dPi_eta s ζ := by simp only [dPi, hroot_eta, sub_self, mul_zero, sub_zero]
  dPi_neg := Disperse.turn
  dPi_rotate := Disperse.rotate
  dPi_smul := Disperse.scale
  dispersion := by
    filter_upwards [Disperse.close, eta_reg.base.eventually] with g hc hr
    exact ⟨Disperse.smooth hr, Disperse.zero hc, hc⟩

/-! ## Regions near the characteristic variety -/
namespace Region
public section
open SmoothBranching.Extensions
variable {e : Mat 4 4} {s : Sense} {ζ : V 4}

lemma metric_cd : ContDiff ℝ ∞ solderMetric :=
  (contDiff_id.matrix_transpose.matrix_mul contDiff_const).matrix_mul contDiff_id

lemma metric_ev : Tendsto solderMetric (𝓝 1) (𝓝 ESU.eta) := by
  simpa only [solderMetric, transpose_one, Matrix.one_mul, Matrix.mul_one] using
    metric_cd.continuous.tendsto (1 : Mat 4 4)

lemma metric_symm (e) : (solderMetric e)ᵀ = solderMetric e := by
  rw [solderMetric, transpose_mul, transpose_mul, transpose_transpose, eta_reg.symm,
    Matrix.mul_assoc]

structure Good (e : Mat 4 4) : Prop where
  reg : RootReg (solderMetric e)
  disp : Dispersion (solderMetric e)

lemma good [DispersionAPI] : ∀ᶠ e in 𝓝 1, Good e := by
  filter_upwards [metric_ev.eventually eta_reg.eventually,
    metric_ev.eventually DispersionAPI.dispersion] with e hr hd
  exact ⟨hr (metric_symm _), hd⟩

@[expose] def Root (e : Mat 4 4) (s : Sense) (ζ : V 4) : Prop :=
  ζ = rootCov (solderMetric e) s (space ζ)

lemma Good.null (h : Good e) (hz : Root e s ζ) : ζ ⬝ᵥ raised e ζ = 0 := by
  rw [hz]; exact h.reg.null _ _

lemma Root.fst (h : Root e s ζ) :
    s.val * (-ζ 0) = hroot (solderMetric e) s (space ζ) := by
  have hc := congrFun h 0
  rw [rootCov, vecT_zero] at hc
  rw [hc, neg_neg, ← mul_assoc, ← sq, val_sq, one_mul]

@[expose] def AxCone (s : Sense) (a : ℝ) (ζ : V 4) : Prop :=
  |s.val * (-ζ 0) - rad (space ζ)| ≤ a * rad (space ζ)

lemma Good.cone (h : Good e) (hz : Root e s ζ) : AxCone s 0.0001 ζ := by
  rw [AxCone, hz.fst]
  exact h.disp.root_close _ _

variable {a b c : ℝ}

lemma AxCone.mono (h : AxCone s a ζ) (hab : a ≤ b) : AxCone s b ζ :=
  le_trans h (mul_le_mul_of_nonneg_right hab (rad_nonneg _))

lemma AxCone.ne (h : AxCone s a ζ) (hz : ζ ≠ 0) : space ζ ≠ 0 := by
  intro he
  rw [AxCone, he, rad_zero, sub_zero, abs_mul, Sense.abs_val, one_mul, abs_neg,
    mul_zero, abs_nonpos_iff] at h
  exact hz (by rw [← vecT_space ζ, he, h, vecT_zero_zero])

lemma AxCone.ev (h : AxCone s a ζ) (hz : ζ ≠ 0) (hab : a < b) :
    ∀ᶠ ζ' in 𝓝 ζ, AxCone s b ζ' := by
  have hrad : ContinuousAt (fun ζ => rad (space ζ)) ζ :=
    continuous_rad.continuousAt.comp
      (cd_space (k := 1) contDiffAt_id).continuousAt
  have hc := (((continuousAt_const (y := s.val)).mul
    (continuous_apply 0).continuousAt.neg).sub hrad).abs
  apply (hc.eventually_lt ((continuousAt_const (y := b)).mul hrad) _).mono
    (fun _ h => h.le)
  exact lt_of_le_of_lt h (mul_lt_mul_of_pos_right hab (rad_pos_iff.mpr (h.ne hz)))

lemma AxCone.time_pos (h : AxCone s a ζ) (ha : a < 1) (hz : ζ ≠ 0) :
    0 < s.val * (-ζ 0) := by
  have hc := mul_lt_mul_of_pos_right ha (rad_pos_iff.mpr (h.ne hz))
  linarith only [hc, (abs_le.mp h).1]

lemma AxCone.time_abs (h : AxCone s a ζ) (ha : a < 1) (hz : ζ ≠ 0) :
    |ζ 0| = s.val * (-ζ 0) := by
  symm
  calc
    _ = |s.val * (-ζ 0)| := (abs_of_pos (h.time_pos ha hz)).symm
    _ = _ := by rw [abs_mul, Sense.abs_val, one_mul, abs_neg]

lemma AxCone.bound (h : AxCone s 0.0001 ζ) : rad (space ζ) ≤ 2 * |ζ 0| := by
  have ht := le_abs_self (s.val * (-ζ 0))
  rw [abs_mul, Sense.abs_val, one_mul, abs_neg] at ht
  linarith only [ht, (abs_le.mp h).1, rad_nonneg (space ζ)]

lemma AxCone.unique (h : AxCone s a ζ) (ha : a < 1)
    {t : Sense} (g : AxCone t b ζ) (hb : b < 1) (hz : ζ ≠ 0) : t = s := by
  have ht := (g.time_abs hb hz).symm.trans (h.time_abs ha hz)
  have hh := mul_right_cancel₀ (right_ne_zero_of_mul (h.time_pos ha hz).ne') ht
  cases s <;> cases t <;> first | rfl | norm_num [Sense.val] at hh

lemma switch_zero (hab : a < b) (h : ¬ AxCone s b ζ) :
    coneSwitch a b s (-ζ 0) (rad (space ζ)) = 0 :=
  coneSwitch_zero hab (le_of_not_ge h)

lemma AxCone.diag (h : AxCone s a ζ) (hab : a < b) (hb : b < 1) (hz : ζ ≠ 0) :
    coneDiag a b ζ = senseMat s := by
  rw [coneDiag, senseMat, senseDiag]
  congr 1
  funext i
  split
  · rename_i he
    rw [he, coneSwitch_one hab (rad_pos_iff.mpr (h.ne hz)) h, Complex.ofReal_one]
  · rename_i he
    rw [switch_zero hab (fun g => he (h.unique (hab.trans hb) g hb hz)), Complex.ofReal_zero]

lemma sense_pi (q : S3) (e s ζ) : senseMat s * symPi q e ζ =
    dPi (solderMetric e) s ζ • senseMat s := by
  rw [symPi, senseMat, senseDiag, diagonal_mul_diagonal]
  ext i j
  simp only [diagonal_apply, Matrix.smul_apply, Complex.real_smul]
  split
  · split
    · rename_i he; rw [he, mul_one, one_mul]; rfl
    · rw [zero_mul, mul_zero]
  · rw [mul_zero]

lemma sense_herm (s : Sense) : (senseMat s)ᴴ = senseMat s := by
  rw [senseMat, senseDiag, diagonal_conjTranspose]
  congr 1
  funext i; simp

lemma tt_herm [SpectralAPI] (s ξ) : (singleTT s ξ)ᴴ = singleTT s ξ := by
  rw [singleTT, conjTranspose_mul, sense_herm, ttMat_herm, senseMat, ttMat_comm]

end
end Region

open Action.Region

public lemma cd_tractor (q : S3) :
    ContDiffAt ℝ ∞ (fun x => ESU.I₀ (0, sph.toSph x)) q.1 := by
  have h := contDiffAt_pi.mp (cdAt_flat_iff.mp (sph.cdAt_iff_incl.mp
    (sph.cdAt_toSph (k := ∞) (sph.incl_ne_zero q))))
  have hz : ContDiffAt ℝ ∞ (fun x => S3.z (sph.toSph x)) q.1 := h _
  have hv : ContDiffAt ℝ ∞ (fun x => S3.xyz (sph.toSph x)) q.1 :=
    contDiffAt_pi.mpr (fun i => h i.castSucc)
  exact hz.prodMk ((cd_vecT contDiffAt_const hv.neg).prodMk (hz.div_const _))

-- Keep unification away from pencil formulas.

attribute [local irreducible] Pencil.Ambient.K Pencil.Ambient.main Pencil.Ambient.conn

public theorem pencilCompactProof [DispersionAPI] [Primitive] [PrimitiveSymbol]
    [Pencil.API] : PencilCompact where
  dot := PrimitiveSymbol.dot
  real_null := by
    filter_upwards [good] with e he
    intro q ζ _ hn
    apply PrimitiveSymbol.real
    rcases (he.reg.null_iff .pos ζ).mp hn with ha | hb
    · exact (he.cone ha).bound
    · exact (he.cone hb).bound
  k := by
    refine .of_forall fun e q ζ hz => ⟨?_, fun r hr => ?_⟩
    · have hp := (PrimitiveSymbol.smooth (q := q) hz).comp (q.1, e, ζ)
        (contDiffAt_fst.prodMk contDiffAt_snd.snd)
      have hc := (cd_tractor q).comp (q.1, e, ζ) contDiffAt_fst
      exact Pencil.API.K_smooth.comp_contDiffAt (q.1, e, ζ)
        (hc.prodMk
          (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.prodMk hp)))
    · simp only [pencilK, PrimitiveSymbol.hom _ _ hr, Real.rpow_zero, one_smul,
        Pencil.API.K_smul hr.ne']
  phase := .of_forall fun e q ζ _ =>
    ⟨Pencil.API.main_smooth.comp_contDiffAt (q.1, e, ζ)
      ((cd_tractor q).comp (q.1, e, ζ) contDiffAt_fst),
      fun _ _ => by rw [Real.rpow_zero, one_smul]; rfl⟩
  conn := by
    refine .of_forall fun e q ζ hz => ⟨?_, fun r hr => ?_⟩
    · have hp := (PrimitiveSymbol.smooth (q := q) hz).comp (q.1, e, ζ)
        (contDiffAt_fst.prodMk contDiffAt_snd.snd)
      have hc := (cd_tractor q).comp (q.1, e, ζ) contDiffAt_fst
      exact Pencil.API.conn_smooth.comp_contDiffAt (q.1, e, ζ) (hc.prodMk hp)
    · simp only [pencilConn, PrimitiveSymbol.hom _ _ hr, Real.rpow_neg_one,
        Pencil.API.conn_smul]

/-! ## Compression of derivatives at the root -/

namespace FluxProof

/-- Differentiating KU=δ V then multiplying on the left by U†. -/
lemma compress {X I J : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype I] [Fintype J]
    {U V : X → Matrix I J ℂ} {K : X → Matrix I I ℂ} {δ : X → ℝ} {x w : X}
    {dK : Matrix I I ℂ} {dδ : ℝ}
    (h : ∀ᶠ y in 𝓝 x, K y * U y = δ y • V y)
    (ha : (K x)ᴴ = K x) (hu : DifferentiableAt ℝ U x)
    (hv : DifferentiableAt ℝ V x) (hz : δ x = 0)
    (hk : HasTan x w K dK) (hd : HasTan x w δ dδ) :
    (U x)ᴴ * dK * U x = dδ • ((U x)ᴴ * V x) := by
  have hb : IsBoundedBilinearMap ℝ
      (Function.uncurry (fun (A : Matrix I I ℂ) (B : Matrix I J ℂ) => A * B)) := by
    let B : Matrix I I ℂ →ₗ[ℝ] Matrix I J ℂ →ₗ[ℝ] Matrix I J ℂ :=
      LinearMap.mk₂ ℝ _ Matrix.add_mul Matrix.smul_mul Matrix.mul_add
        (fun _ _ _ => Matrix.mul_smul ..)
    let L := (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap
    exact L.isBoundedBilinearMap
  have hh := tan_eq (hk.bilinear hb (.of_diff hu)) (hd.smul (.of_diff hv)) h
  have h₀ : (U x)ᴴ * K x = 0 := by
    rw [← ha, ← conjTranspose_mul, h.self_of_nhds, hz, zero_smul, conjTranspose_zero]
  rw [Matrix.mul_assoc, ← Matrix.mul_smul]
  rw [hz, zero_smul, add_zero] at hh
  rw [← hh, Matrix.mul_add, ← Matrix.mul_assoc _ (K x), h₀, Matrix.zero_mul, add_zero]

variable {e : Mat 4 4} {s : Sense} {ζ : V 4}

-- Use δ=s*(-ζ₀ - s*hroot) in the derivative.

def delta (s : Sense) (e : Mat 4 4) (ζ : V 4) : ℝ :=
  s.val * (-ζ 0 - s.val * hroot (solderMetric e) s (space ζ))

lemma delta_time (he : Good e) (h : Root e s ζ) (hz : ζ ≠ 0) :
    HasTan ζ (vecT 1 0) (delta s e) (-s.val) := by
  have ht := HasTan.id ζ (vecT 1 0)
  have hs : HasTan ζ (vecT 1 0) (fun x => space x) 0 := by
    have hx := ht.sp
    change HasTan _ _ _ (space (vecT 1 0)) at hx
    rw [space_vecT] at hx; exact hx
  have hd := tan_signed s (.const _ _ (solderMetric e)) hs he.reg
    ((he.cone h).ne hz) (transpose_zero)
  rw [zero_dotProduct, readReal_zero, sub_zero] at hd
  have hb := (HasTan.const _ _ s.val).mul (((ht.eval 0).neg).sub hd)
  simpa only [vecT_zero, zero_mul, sub_zero, mul_neg, mul_one, zero_add] using! hb

lemma delta_solder (he : Good e) (h : Root e s ζ) (hz : ζ ≠ 0) (d : Mat 4 4) :
    HasTan e d (fun e => delta s e ζ)
      (s.val * (raised e ζ ⬝ᵥ (solderVar e d *ᵥ raised e ζ)) / (2 * raised e ζ 0)) := by
  have ht : HasTan e d solderMetric (solderVar e d) := by
    have hi := HasTan.id e d
    simpa only [Matrix.mul_zero, add_zero] using!
      (hi.transpose.matrix_mul (.const _ _ ESU.eta)).matrix_mul hi
  have hs : (solderVar e d)ᵀ = solderVar e d := by
    simp only [solderVar, transpose_add, transpose_mul, eta_reg.symm,
      transpose_transpose, Matrix.mul_assoc]; rw [add_comm]
  have hd := tan_signed s ht (.const _ _ (space ζ)) he.reg ((he.cone h).ne hz) hs
  have hb := (HasTan.const _ _ s.val).mul ((HasTan.const _ _ (-ζ 0)).sub hd)
  have hr : rootVec (solderMetric e) s (space ζ) = raised e ζ :=
    congrArg (raised e) (Eq.symm h)
  simp only [zero_mul, zero_dotProduct, zero_sub, neg_neg, zero_add, readReal, hr] at hb
  rw [mul_div_assoc]
  exact hb

/-! ### Time-column contraction -/

lemma clock_delta (he : Good e) (h : Root e s ζ) (hz : ζ ≠ 0) :
    s.val * (raised e ζ ⬝ᵥ (solderVar e (Pencil.clockVar e) *ᵥ raised e ζ)) /
      (2 * raised e ζ 0) = -|ζ 0| := by
  let v := raised e ζ
  have hv : v = rootVec (solderMetric e) s (space ζ) := congrArg (raised e) h
  have hlow : solderMetric e *ᵥ v = ζ := by
    rw [hv, he.reg.base.lower_rootVec]; exact Eq.symm h
  have hn : v 0 ≠ 0 := hv.symm ▸ he.reg.base.time_ne s ((he.cone h).ne hz)
  let J : Mat 4 4 := Matrix.single 0 0 1
  have hd : solderVar e (Pencil.clockVar e) = Jᵀ * solderMetric e + solderMetric e * J := by
    simp only [solderVar, Pencil.clockVar, J, transpose_mul, solderMetric, Matrix.mul_assoc]
  change _ * (v ⬝ᵥ (_ *ᵥ v)) / (2 * v 0) = _
  rw [hd, add_mulVec, ← mulVec_mulVec, hlow, ← mulVec_mulVec, dotProduct_add,
    swap_pair (metric_symm _) v, hlow,
    dotProduct_mulVec, vecMul_transpose]

  have hj : J *ᵥ v = Pi.single 0 (v 0) := by rw [single_mulVec, one_mul]; rfl
  rw [hj, single_dotProduct, (he.cone h).time_abs (by norm_num) hz,
    div_eq_iff (mul_ne_zero (by norm_num) hn)]
  ring

lemma sky [Screen.API] :
    ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ θ, ‖θ‖ ≤ 2 → Screen.regular e θ := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    ((isCompact_closedBall (0 : V 3) 2).eventually_forall_of_forall_eventually
      (fun θ _ => Screen.API.regular_open.mem_nhds
        (show (1, θ) ∈ {x | Screen.regular x.1 x.2} from Screen.API.regular_one θ)))

lemma screen_compression
    {q : S3} {U : Matrix Ix.State WaveIx ℂ} {w : Fin 4 → ℂ}
    (hs : Pencil.Sound e) (he : Good e)
    (hr : ∀ θ, ‖θ‖ ≤ 2 → Screen.regular e θ)
    (h : Root e s ζ) (hz : ζ ≠ 0)
    (hp : ∀ x, Pencil.Polar q e ζ w (U *ᵥ x))
    (hc : Uᴴ * Pencil.dK q e (Pencil.clockVar e) * U =
      (-|ζ 0|) • singleTT s (space ζ))
    (θ : V 3) (a : ℝ) (ha : ζ = a • Screen.cov θ) :
    Uᴴ * (Screen.matrix e θ)ᴴ * Screen.matrix e θ * U =
      (Screen.weight q e θ * |a|) • singleTT s (space ζ) := by
  have habs : |ζ 0| = |a| := by
    rw [ha, Pi.smul_apply, Screen.cov, vecT_zero, smul_eq_mul, mul_neg_one, abs_neg]
  have hθ : ‖θ‖ ≤ 2 := by
    have hb := (he.cone h).bound
    have hx : space ζ = a • θ := by
      rw [ha]
      change a • space (vecT (-1) θ) = _
      rw [space_vecT]
    rw [hx, rad_smul, habs, mul_comm 2] at hb
    refine (norm_le_rad _).trans ((mul_le_mul_iff_right₀ (abs_pos.mpr ?_)).mp hb)
    rintro rfl; rw [zero_smul] at ha; exact hz ha
  have hp' (x) : Pencil.Polar q e (a • Screen.cov θ) w (U *ᵥ x) := ha ▸ hp x
  have hm : Uᴴ * (Screen.matrix e θ)ᴴ * Screen.matrix e θ * U =
      (-(Screen.weight q e θ : ℂ)) • (Uᴴ * Pencil.dK q e (Pencil.clockVar e) * U) := by
    have hf (x y) := hs.screen (hr θ hθ) (hp' x) (hp' y)
    simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec] at hf
    ext i j
    have hd := hf (star (Pi.single i 1)) (Pi.single j 1)
    simp only [star_star, single_dotProduct, one_mul, mulVec_single_one, col_apply] at hd
    simpa only [Matrix.smul_apply, smul_eq_mul, conjTranspose_mul, Matrix.mul_assoc] using hd
  rw [hm, hc, habs, neg_smul, Complex.coe_smul, neg_smul, smul_neg, neg_neg, smul_smul]

lemma dif {I J : Type} [Fintype I] [Fintype J] {a : ASym I J} {m : ℝ}
    (h : CompactSym m a) :
    ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ q ζ, ζ ≠ 0 →
      DifferentiableAt ℝ (a q e) ζ ∧ DifferentiableAt ℝ (fun x => a q x ζ) e := by
  filter_upwards [h] with e h
  intro q ζ hz
  have ht := (h q ζ hz).1
  have hi : sph.toSph q.1 = q := sph.toSph_incl q
  constructor
  · simpa only [Function.comp_def, hi] using! (ht.comp ζ
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)
  · simpa only [Function.comp_def, hi] using! (ht.comp e
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt (by simp)

variable [KitSym]

lemma reduction [DispersionAPI] {q : S3} (hf : SymbolFiber q e ζ)
    (h : AxCone s 0.009 ζ) (hz : ζ ≠ 0) :
    symK q e ζ * symU q e ζ = delta s e ζ • symV q e ζ := by
  have hv := hf.v_cone
  rw [h.diag (by norm_num) (by norm_num) hz] at hv
  have hd : dPi (solderMetric e) s ζ = delta s e ζ := by
    rw [dPi_cone _ _ _ (h.mono (by norm_num)), delta, mul_sub, ← mul_assoc s.val s.val,
      ← sq, val_sq, one_mul]
  rw [hf.reduction, ← hv, Matrix.mul_assoc, sense_pi, Matrix.mul_smul, hd]

public theorem fluxProof [Primitive] [KitPencil] [KitSymOK] [PencilCompact]
    [Pencil.API] [Pencil.KernelAPI] [Screen.API] [DispersionAPI] [SpectralAPI] :
    KitFlux where
  flux := by
    filter_upwards [sky, Pencil.KernelAPI.sound, good, PencilCompact.real_null,
      KitSymOK.fiber.eventually_nhds, dif KitSymOK.k, dif KitSymOK.u, dif KitSymOK.v]
      with e hr hs he hreal hff hdK hdU hdV
    intro q ζ hz s h
    change Root e s ζ at h
    have hf := hff.self_of_nhds q ζ hz
    have hc : AxCone s 0.009 ζ := (he.cone h).mono (by norm_num)
    have hd : delta s e ζ = 0 := by
      rw [delta, ← h.fst, ← mul_assoc s.val s.val, ← sq, val_sq, one_mul, sub_self, mul_zero]
    have hp : symK q e ζ * symU q e ζ = 0 := by rw [reduction hf hc hz, hd, zero_smul]
    have hu : (symU q e ζ)ᴴ * symV q e ζ = singleTT s (space ζ) := by
      rw [← tt_herm, ← hf.root s h, conjTranspose_mul, conjTranspose_conjTranspose]
    have hcpr (d : Mat 4 4) := compress
      (hff.mono fun _ hi => reduction (hi q ζ hz) hc hz)
      hf.k_herm (hdU q ζ hz).2 (hdV q ζ hz).2 hd
      (dK := Pencil.dK q e d)
      (by
        refine ⟨(hdK q ζ hz).2, ?_⟩
        simp only [KitPencil.k]
        exact (Pencil.API.K_hasFDeriv ..).2 d)
      (delta_solder he h hz d)
    simp only [hu] at hcpr
    refine ⟨h, hp, hcpr, ?_, ?_⟩
    · rw [← hu]
      refine compress ?_ hf.k_herm (hdU q ζ hz).1 (hdV q ζ hz).1 hd
        (.of_diff (hdK q ζ hz).1) (delta_time he h hz)
      filter_upwards [(he.cone h).ev hz (show (0.0001:ℝ) < 0.009 by norm_num),
        eventually_ne_nhds hz] with z hc hz
      exact reduction (hff.self_of_nhds q z hz) hc hz
    · refine screen_compression (w := primitiveSym q ζ) hs he hr h hz (fun x => ?_) ?_
      · refine ⟨hz, he.null h, PencilCompact.dot hz, hreal q ζ hz (he.null h), ?_⟩
        rw [← KitPencil.k, mulVec_mulVec, hp, zero_mulVec]
      · rw [hcpr, clock_delta he h hz]
end FluxProof

/-! ## Further TT algebra for the pole and congruence arguments -/
namespace FitProof

variable {I J K : Type} {q : S3} {e : Mat 4 4} {ζ : V 4} {s : Sense}
local notation:max A:max "⟡" => A q e ζ

/-! ### Rank argument -/

section
variable [Fintype I] [DecidableEq I]

public lemma rank_trace_two (M : Matrix I I ℂ) (hid : M * M = M) (ht : M.trace = 2) :
    Module.finrank ℂ (LinearMap.range M.toLin') = 2 := by
  have hi : LinearMap.IsProj (LinearMap.range M.toLin') M.toLin' :=
    (LinearMap.isProj_range_iff_isIdempotentElem _).mpr
      (show _ ∘ₗ _ = _ from (toLin'_mul M M).symm.trans (congrArg _ hid))
  rw [← trace_toLin'_eq, hi.trace] at ht
  exact_mod_cast ht

omit [DecidableEq I] in
public lemma rank_dual [Fintype J]
    (A : Submodule ℂ (I → ℂ)) (B : Submodule ℂ (J → ℂ))
    (hd : Module.finrank ℂ A = Module.finrank ℂ B)
    (u : Matrix J I ℂ) (v : Matrix I J ℂ)
    (hu : ∀ x ∈ A, u *ᵥ x ∈ B)
    (hl : ∀ x ∈ A, v *ᵥ (u *ᵥ x) = x) :
    ∀ y ∈ B, v *ᵥ y ∈ A ∧ u *ᵥ (v *ᵥ y) = y := by
  classical
  let t := (u.toLin'.comp A.subtype).codRestrict B (fun x => hu _ x.2)
  have ht : Function.Injective t := fun x y h =>
    Subtype.ext <| (hl _ x.2).symm.trans
      ((congrArg (v *ᵥ ·) (congrArg Subtype.val h)).trans (hl _ y.2))
  intro y hy
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp ht ⟨y,hy⟩
  have he : u *ᵥ x.val = y := congrArg Subtype.val hx
  rw [← he, hl _ x.2]
  exact ⟨x.2, rfl⟩

end

public section

lemma nest [Fintype I] {a : Matrix J I ℂ} {x y : Matrix I I ℂ}
    (ha : a * x = a) (h : x * y = x) : a * y = a := by
  calc a * y = (a * x) * y := by rw [ha]
       _ = a := by rw [Matrix.mul_assoc, h, ha]

lemma supportAdj [Fintype I] {a : Matrix J I ℂ} {x : Matrix I I ℂ}
    (ha : a * x = a) (hx : xᴴ = x) : x * aᴴ = aᴴ := by
  have h := congrArg conjTranspose ha
  rwa [conjTranspose_mul, hx] at h

lemma pi_adj : symPi⟡ᴴ = symPi⟡ := by
  rw [symPi, diagonal_conjTranspose]
  exact congrArg _ (funext fun i => Complex.conj_ofReal _)

variable {a b c d : ℝ} {ξ : V 3}

lemma sense_idem (s : Sense) : senseMat s * senseMat s = senseMat s := by
  rw [senseMat, senseDiag, diagonal_mul_diagonal]
  congr 1; funext i; split <;> simp

lemma cone_support (hab : a < b) (hx : ttConeDiag a b ζ ≠ 0) :
    ∃ s, AxCone s b ζ := by
  contrapose! hx
  have h : coneDiag a b ζ = 0 := by
    ext i j
    simp [coneDiag, diagonal_apply, switch_zero hab (hx _)]
  rw [ttConeDiag, h, Matrix.mul_zero]

lemma cone_sense (hz : ζ ≠ 0) (hab : a < b) (hb : b < 1) (h : AxCone s b ζ) :
    ttConeDiag a b ζ * senseMat s = ttConeDiag a b ζ := by
  rw [ttConeDiag, Matrix.mul_assoc]
  congr 1
  rw [coneDiag, senseMat, senseDiag, diagonal_mul_diagonal]
  congr 1
  funext i
  split
  · rw [mul_one]
  · rename_i he
    rw [switch_zero hab (fun hc => he (h.unique hb hc hb hz)),
      Complex.ofReal_zero, zero_mul]

variable [SpectralAPI]

lemma tt_idem (hx : ξ ≠ 0) : singleTT s ξ * singleTT s ξ = singleTT s ξ := by
  have hc : ttMat ξ * senseMat s = senseMat s * ttMat ξ := ttMat_comm ξ _
  rw [singleTT, Matrix.mul_assoc, ← Matrix.mul_assoc (ttMat ξ), hc,
    Matrix.mul_assoc, ttMat_mul hx, ← Matrix.mul_assoc, sense_idem]

lemma tt_rank (hx : ξ ≠ 0) :
    Module.finrank ℂ (LinearMap.range (singleTT s ξ).toLin') = 2 :=
  rank_trace_two _ (tt_idem hx) ((trace_mul_comm ..).trans (ttMat_trace s hx))

lemma tt_cone_comm : ttMat (space ζ) * coneDiag a b ζ =
    coneDiag a b ζ * ttMat (space ζ) := by
  have h := ttMat_comm (space ζ) (fun s => coneSwitch a b s (-ζ 0) (rad (space ζ)))
  rw [senseDiag] at h
  exact h

lemma cone_adj : (ttConeDiag a b ζ)ᴴ = ttConeDiag a b ζ := by
  have h : (coneDiag a b ζ)ᴴ = coneDiag a b ζ := by
    rw [coneDiag, diagonal_conjTranspose]
    exact congrArg _ (funext fun i => Complex.conj_ofReal _)
  rw [ttConeDiag, conjTranspose_mul, h, ttMat_herm, tt_cone_comm]

lemma cone_tt (hz : ζ ≠ 0) (hab : a < b) :
    ttConeDiag a b ζ * ttMat (space ζ) = ttConeDiag a b ζ := by
  by_cases hx : ttConeDiag a b ζ = 0
  · rw [hx, Matrix.zero_mul]
  obtain ⟨s,h⟩ := cone_support hab hx
  rw [ttConeDiag, tt_cone_comm, Matrix.mul_assoc, ttMat_mul (h.ne hz)]

lemma cone_tt_eq (hz : ζ ≠ 0) (hab : a < b) (hb : b < 1) (h : AxCone s a ζ) :
    ttConeDiag a b ζ = singleTT s (space ζ) := by
  rw [ttConeDiag, tt_cone_comm, h.diag hab hb hz, singleTT]

end

end FitProof

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.dispersionProof
  SmoothBranching.ADS.Action.monoSpectralProof
  SmoothBranching.ADS.Action.pencilCompactProof
  SmoothBranching.ADS.Action.FluxProof.fluxProof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
