module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseProofMultiplier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Embedding via spectral sums

This file proves the basic synthesis bounds (before commuting with
derivatives). We estimate evaluation as a dual coefficient vector.
Continuity follows already from weak continuity of that vector.

For scaled versions we estimate spatial and temporal factors separately:
spatial evaluation with weight `(1 + slam / P)^2` costs `P^(3/2)`,
temporal evaluation with `1 + |τ| / P` costs `√P`. Both are reduced to
a numerical summation via the exact spectral projector norm.

Also here the scalar temporal Fourier analysis API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section
noncomputable section

open Micro MeasureTheory Set Filter
open scoped ComplexConjugate Topology

variable {I J X K : Type}

namespace Modes
variable [MeasurableSpace X] (w : Modes X K)

/-- Point evaluation in spectral coordinates. -/
@[expose] def delta (x : X) : Arr K := fun k => conj (w.mode k x)

theorem delta_conj (x k) : conj (w.delta x k) = w.mode k x := by simp [delta]

variable [MetricSpace X]

/-- Criterion for uniform synthesis. -/
structure Uniform (z : Wt K) (C : ℝ) : Prop where
  cont (k) : Continuous (w.mode k)
  wrap (k x) : w.mode k (w.wrap x) = w.mode k x
  dual (x) : Ball z⁻¹ (w.delta x) C

namespace Uniform
attribute [local instance] Basis.finite

variable {w} {z : Wt K} {C : ℝ} (h : w.Uniform z C) {u : Arr K}
include h

theorem cont_pair (hu : Fits z u) : Continuous (fun x => pair (w.delta x) u) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hd : Continuous w.delta := continuous_pi fun k => (h.cont k).star
  exact Fits.tendsto_pair' (by rwa [inv_inv]) (hd.tendsto x) (.of_forall h.dual)

variable [w.Basis]

omit h [MetricSpace X] in
private theorem cf_fin (hu : FinSupp u) : w.cf₀ (fun x => pair (w.delta x) u) = u := by
  let F : Arr K →ₗ[ℂ] Arr X := {
    toFun := fun u x => pair (w.delta x) u
    map_add' _ _ := funext fun _ => pair_add_right ..
    map_smul' _ _ := funext fun _ => pair_smul_right ..
  }
  exact FinSupp.induction (fun u => w.cf₀ (F u) = u) (by simp)
    (fun k => by
      rw [show F (unit k) = w.mode k from funext fun _ =>
        (pair_unit_right ..).trans (delta_conj ..), cf₀_mode])
    (fun _ _ hu => by rw [map_smul, map_smul, hu])
    (fun _ _ hu hv => by rw [map_add, map_add, hu, hv]) hu

variable [BorelSpace X]

private theorem lp (hu : Fits z u) {p} :
    MemLp (fun x => pair (w.delta x) u) p w.μ :=
  .of_bound (h.cont_pair hu).aestronglyMeasurable _
    (.of_forall fun x => (h.dual x).pair_le hu.self)

variable [Countable K]

private theorem cf (hu : Fits z u) : w.cf₀ (fun x => pair (w.delta x) u) = u := by
  funext k
  rw [w.cf₀_apply (memLp_one_iff_integrable.mp (h.lp hu))]
  refine tendsto_nhds_unique ?_ (tendsto_pi_nhds.mp (tendsto_proj u) k)
  have hk : Integrable (w.mode k) w.μ := memLp_one_iff_integrable.mp (w.memLp_mode k)
  refine Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun (t : Finset K) x => conj (w.mode k x) * pair (w.delta x) (projOp ↑t u))
    _ ?_ ?_ (hk.norm.mul_const (C * wnorm z u)) ?_)
  · exact .of_forall fun t =>
      (w.cf₀_apply (memLp_one_iff_integrable.mp (h.lp (hu.self.proj ↑t).fits)) k).symm.trans
        (congrFun (cf_fin (.proj_finset t u)) k)
  · exact .of_forall fun t =>
      (w.integrable_summand (memLp_one_iff_integrable.mp (h.lp (hu.self.proj ↑t).fits)) k).1
  · exact .of_forall fun _ => .of_forall fun x => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left ((h.dual x).pair_le (hu.self.proj _)) (norm_nonneg _)
  · exact .of_forall fun x =>
      ((h.dual x).fits.tendsto_pair (tendsto_proj u) (.of_forall fun _ => hu.self.proj _)).const_mul _

variable [w.Cell]

theorem fn₀ (hu : Fits z u) (x) : w.fn₀ u x = pair (w.delta x) u :=
  calc _ = w.fn₀ (w.cf₀ (fun y => pair (w.delta y) u)) x := by rw [h.cf hu]
       _ = pair (w.delta (w.wrap x)) u := w.fn₀_cf₀_at (h.lp hu) (h.cont_pair hu).continuousAt
       _ = _ := by rw [show w.delta (w.wrap x) = w.delta x from
                      funext fun k => congrArg conj (h.wrap k x)]

theorem cont₀ (hu : Fits z u) : Continuous (w.fn₀ u) := by
  rw [funext (h.fn₀ hu)]
  exact h.cont_pair hu

theorem series (hu : Fits z u) (x) :
    HasSum (fun k => w.mode k x * u k) (w.fn₀ u x) := by
  rw [h.fn₀ hu]
  simpa only [delta_conj] using (h.dual x).fits.hasSum_pair hu

variable {v : Arr (K × I)}

theorem continuous (hv : Fits z.fiber v) : Continuous (w.fn v) :=
  continuous_pi fun i => by
    simp only [fn_def]; exact h.cont₀ (hv.pr i)

theorem series_fn (hv : Fits z.fiber v) (x i) :
    HasSum (fun k => w.mode k x * v (k,i)) (w.fn v x i) := by
  rw [fn_def]; exact h.series (hv.pr i) x

theorem series_wave (hv : Fits z.fiber v) (x) :
    HasSum (fun p => v p • w.wave p x) (w.fn v x) := by
  apply Pi.hasSum.mpr
  intro i
  have hi : Function.Injective (fun k : K => (k,i)) := fun _ _ e => congrArg Prod.fst e
  refine (hi.hasSum_iff ?_).mp ((h.series_fn hv x i).congr_fun fun k => by
    simp [wave, mul_comm])
  rintro ⟨k,j⟩ hn
  have : i ≠ j := fun e => hn ⟨k,Prod.ext rfl e⟩
  simp [wave, this]

theorem norm [Fintype I] {A} (hv : Ball z.fiber v A) (x) :
    ‖w.fn v x‖ ≤ C * A :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (h.dual x).nonneg hv.nonneg)).mpr fun i => by
    rw [fn_def, h.fn₀ (hv.pr i).fits]
    exact (h.dual x).pair_le (hv.pr i)

end Uniform
end Modes

namespace Build

/-! ## Spectral sums -/

theorem ball_two {w v z : Wt I} {u : Arr I} {A B c d : ℝ}
    (hu : Ball w u A) (hv : Ball v u B) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ i, z i ≤ max (c * w i) (d * v i)) :
    Ball z u (c*A + d*B) where
  nonneg := add_nonneg (mul_nonneg hc hu.nonneg) (mul_nonneg hd hv.nonneg)
  bound s := calc
    _ ≤ ∑ i ∈ s, ((c * (w i * ‖u i‖)) ^ 2 + (d * (v i * ‖u i‖)) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc, ← mul_assoc]
      have := z.pos i
      rcases le_max_iff.mp (h i) with h | h
      · refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
        gcongr
      · refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
        gcongr
    _ = c^2 * (∑ i ∈ s, (w i * ‖u i‖)^2) + d^2 * (∑ i ∈ s, (v i * ‖u i‖)^2) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, mul_pow]
    _ ≤ c^2 * A^2 + d^2 * B^2 := by gcongr; exact hu.bound _; exact hv.bound _
    _ ≤ _ := by
      rw [add_sq, mul_pow, mul_pow]
      have := hu.nonneg; have := hv.nonneg
      gcongr
      exact le_add_of_nonneg_right (by positivity)

/-- Both spatial and temporal sums use this elementary comparison. -/
private theorem tail {P : ℝ} (hp : 0 < P) :
    ∃ b ≤ P, HasSum (fun n : ℕ => ((1 + (n+1) / P) ^ 2)⁻¹) b := by
  let g (n : ℕ) := P / (1 + n/P)
  have hb (N) : ∑ n ∈ Finset.range N, ((1 + (n+1) / P) ^ 2)⁻¹ ≤ P :=
    calc
      _ ≤ ∑ n ∈ Finset.range N, (g n - g (n+1)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        simp only [g, Nat.cast_add, Nat.cast_one]
        field_simp
        nlinarith
      _ ≤ P := by
        rw [Finset.sum_range_sub']
        simp only [g, Nat.cast_zero, zero_div, add_zero, div_one]
        exact sub_le_self _ (by positivity)
  obtain ⟨b,h⟩ := summable_of_sum_range_le (fun _ => by positivity) hb
  exact ⟨_, le_of_tendsto' h.tendsto_sum_nat hb, h⟩

open scoped Real

section
variable [Period] {P : ℝ}

@[expose] def timeCost (hp : 1 ≤ P) : Wt ℤ :=
  ⟨fun k => 1 + |tau k| / P, fun _ => by positivity⟩

private theorem time_sum (hp : 1 ≤ P) :
    ∃ b ≤ P * Period.len, HasSum (fun k => ((timeCost hp k) ^ 2)⁻¹) b := by
  have hr := Period.rad_pos
  obtain ⟨b,hb,h⟩ := tail (P := Period.rad * P) (by positivity)
  let f (k : ℤ) := ((timeCost hp k) ^ 2)⁻¹
  have h₁ : HasSum (fun n : ℕ => f (n+1)) b := h.congr_fun fun n => by
    simp [f, timeCost, tau, abs_div, abs_of_pos hr, abs_of_pos (show 0 < (n:ℝ)+1 by positivity),
      div_div]
  have h₂ : HasSum (fun n => f (Int.ofNat n)) (b+1) := by
    have h' := (hasSum_nat_add_iff (f := fun n : ℕ => f n) 1).mp (by simpa using h₁)
    simpa [f,timeCost] using h'
  have h₃ : HasSum (fun n => f (Int.negSucc n)) b := h₁.congr_fun fun n => by
    change f (-((n+1 : ℕ) : ℤ)) = f (n+1)
    simp only [f, timeCost, tau_neg, abs_neg, Nat.cast_add, Nat.cast_one]
  refine ⟨_, ?_, (h₂.int_rec h₃).congr_fun (fun k => by cases k <;> rfl)⟩
  have h1 := one_le_mul_of_one_le_of_one_le Period.valid hp
  unfold Period.len
  nlinarith [Real.two_le_pi]

theorem time_unif (hp : 1 ≤ P) : timeWaves.Uniform (timeCost hp) (√P) where
  cont k := (mode_smooth k).continuous
  wrap k t := congrFun (time_comp (periodic_tmode k)) t
  dual t := by
    obtain ⟨b,hb,h⟩ := time_sum hp
    refine .of_energy ((h.div_const Period.len).congr_fun fun k => ?_) (by positivity) ?_
    · simp [Modes.delta, timeWaves, tmode, mul_pow, Real.sq_sqrt Period.len_pos.le, div_eq_mul_inv]
    · rw [Real.sq_sqrt (by positivity)]
      exact (div_le_iff₀ Period.len_pos).mpr hb

end

section
variable [PeterAPI] {P : ℝ}

@[expose] def spaceCost (hp : 1 ≤ P) : Wt S3.Freq :=
  ⟨fun l => (1 + slam l / P)^2, fun l => by have := slam_pos l; positivity⟩

theorem space_unif (hp : 1 ≤ P) : spaceWaves.Uniform (spaceCost hp) (P*√P) where
  cont l := (PeterAPI.psi_cm l).continuous
  wrap _ _ := rfl
  dual x := by
    classical
    refine ⟨by positivity, fun s => ?_⟩
    obtain ⟨b,hb,h⟩ := tail (P := P) (by positivity)
    let ns := s.image Sigma.fst
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := ns.sigma (fun _ => Finset.univ))
      (fun i hi => Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hi, Finset.mem_univ _⟩)
      (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [Finset.sum_sigma]
    refine le_trans ?_ ((sum_le_hasSum ns (fun _ _ => by positivity) (h.mul_left (P^2))).trans ?_)
    · refine Finset.sum_le_sum fun n _ => ?_
      simp only [Wt.inv_apply, Modes.delta, spaceWaves, Complex.norm_conj, spaceCost, slam,
        S3.deg, mul_pow, ← Finset.mul_sum, PeterAPI.psi_projector]
      have hpi : 1 ≤ 2 * π ^ 2 := by nlinarith [Real.two_le_pi]
      field_simp
      rw [mul_assoc]
      refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) hpi)
      gcongr 1; linarith
    · rw [mul_pow, Real.sq_sqrt (by positivity)]
      gcongr

variable [Period]

@[expose] def cylCost (hp : 1 ≤ P) : Wt CIdx :=
  (timeCost hp).fiber * (spaceCost hp).pull Prod.snd

theorem cyl_unif (hp : 1 ≤ P) : cylWaves.Uniform (cylCost hp) (P^2) where
  cont k := ((time_unif hp).cont k.1 |>.comp continuous_fst).mul
    ((space_unif hp).cont k.2 |>.comp continuous_snd)
  wrap k x := congrArg (· * S3.psi k.2 x.2) ((time_unif hp).wrap k.1 x.1)
  dual x := by
    classical
    refine ⟨sq_nonneg _, fun s => ?_⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := (s.image Prod.fst) ×ˢ (s.image Prod.snd))
      (fun i hi => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi, Finset.mem_image_of_mem _ hi⟩)
      (fun _ _ _ => sq_nonneg _)).trans ?_
    refine le_trans ?_ ((mul_le_mul (((time_unif hp).dual x.1).bound (s.image Prod.fst))
      (((space_unif hp).dual x.2).bound (s.image Prod.snd)) (by positivity) (by positivity)).trans ?_)
    · rw [Finset.sum_product, Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_)
      simp only [cylCost, Wt.inv_apply, Wt.mul_apply, Modes.delta, Complex.norm_conj,
        cylWaves, cmode, norm_mul]
      rw [mul_inv, mul_mul_mul_comm, mul_pow]
      rfl
    · rw [mul_pow, Real.sq_sqrt (by positivity)]; exact le_of_eq (by ring)

end

theorem ball_scaled (a : SobWt I) (n : ℕ) {P A : ℝ} (hp : 1 ≤ P)
    {u : Arr I} (hu : Ball 1 u A) (hv : Ball (a n) u (P^n * A))
    {z : Wt I} (hz : ∀ i, z i ≤ (1 + a.freq i / P)^n) :
    Ball z u (2^(n+1) * A) := by
  refine (ball_two hu hv (c := 2^n) (d := 2^n / P^n) (by positivity) (by positivity) ?_).mono ?_
  · intro i
    rw [Wt.one_apply, mul_one, SobWt.apply, Real.rpow_natCast, ← div_pow, ← mul_pow,
      div_mul_eq_mul_div, mul_div_assoc]
    refine (hz i).trans ?_
    have := a.freq_pos i
    rcases le_total (a.freq i / P) 1 with h | h
    · apply le_max_of_le_left; gcongr; linarith
    · apply le_max_of_le_right; gcongr; linarith
  · exact le_of_eq (by rw [pow_succ]; field_simp; ring)

theorem unif_std [MeasurableSpace X] [MetricSpace X] {w : Modes X I}
    (a : SobWt I) (n : ℕ) {z : Wt I} (h : w.Uniform z 1)
    (hz : ∀ i, z i ≤ (1 + a.freq i / 1)^n) :
    w.Uniform (a n) (2^n) where
  cont := h.cont
  wrap := h.wrap
  dual x := by
    rw [← mul_one (2^n:ℝ)]
    refine (h.dual x).wmono_mul (by positivity) (fun i => ?_)
    simp only [Wt.inv_apply, ← div_eq_mul_inv]
    rw [← one_div, div_le_div_iff₀ (Wt.pos ..) (z.pos i), one_mul, SobWt.apply,
      Real.rpow_natCast, ← mul_pow]
    refine (hz i).trans ?_
    have := a.one_le_freq i
    gcongr; linarith

variable {P A : ℝ}

theorem timeCost_le [Period] (hp : 1 ≤ P) (k) :
    timeCost hp k ≤ (1 + tlam k / P)^1 := by
  rw [pow_one]
  exact add_le_add (le_refl 1) (div_le_div_of_nonneg_right (abs_tau_le k) (by positivity))

private theorem cylCost_le [Period] (hp : 1 ≤ P) (k) :
    cylCost hp k ≤ (1 + lam k / P)^3 := by
  change (1 + |tau k.1| / P) * (1 + slam k.2 / P)^2 ≤ _
  rw [pow_succ' _ 2]
  have := lam_pos k
  have := slam_pos k.2
  gcongr
  · exact (abs_tau_le _).trans (tlam_le_lam _)
  · exact slam_le_lam _

theorem tUnity [Period] : timeWaves.Uniform (tFreq 1) 2 :=
  by simpa using unif_std tFreq 1 (by simpa using time_unif le_rfl) (timeCost_le le_rfl)

section
variable [PeterAPI]

theorem cUnity [Period] : cylWaves.Uniform (fullFreq 3) 8 := by
  convert unif_std fullFreq 3 (by simpa using cyl_unif le_rfl) (cylCost_le le_rfl); norm_num

theorem sUnity : spaceWaves.Uniform (sFreq 2) 4 := by
  have h := space_unif le_rfl
  rw [Real.sqrt_one, mul_one] at h
  convert unif_std sFreq 2 h (fun _ => le_rfl); norm_num

variable [Fintype I]

theorem cScaled [Period] (hp : 1 ≤ P) {u : CField I} (hu : Ball 1 u A)
    (hv : Ball (full 3) u (P^3 * A)) (x) :
    ‖toFn u x‖ ≤ 16 * P^2 * A := by
  have h : Ball (cylCost hp).fiber u _ := ball_scaled full 3 hp hu (by exact_mod_cast hv)
    (fun i => cylCost_le hp i.1)
  exact ((cyl_unif hp).norm h x).trans_eq (by ring)

theorem sScaled (hp : 1 ≤ P) {u : SField I} (hu : Ball 1 u A)
    (hv : Ball (spat 2) u (P^2 * A)) (x) :
    ‖stoFn u x‖ ≤ 16 * (P * √P) * A := by
  have h : Ball (spaceCost hp).fiber u _ := ball_scaled spat 2 hp hu (by exact_mod_cast hv)
    (fun _ => le_rfl)
  have := hu.nonneg
  refine ((space_unif hp).norm h x).trans ?_
  rw [mul_comm 16 _, mul_assoc _ 16]
  gcongr
  norm_num

end

/-! ## Scalar temporal Fourier analysis -/

section
open Modes
variable [Period]

theorem zero_int {f f' : ℝ → ℂ} (hp : Function.Periodic f Period.len)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hi : Integrable f' timeVol) :
    (∫ t, f' t ∂timeVol) = 0 := by
  rw [timeVol, ← intervalIntegral.integral_of_le Period.len_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Period.len_pos.le).mpr hi),
    sub_eq_zero]
  simpa using hp 0

private theorem mode_deriv (k t) :
    HasDerivAt (tmode k) (-Complex.I * tau k * tmode k t) t := by
  rw [tmode, ← mul_div_assoc]
  exact (char_deriv k t).div_const (√Period.len : ℂ)

theorem tc_int {f} (hf : Integrable f timeVol) (k) :
    tcoeff f k = ∫ t, conj (tmode k t) * f t ∂timeVol :=
  timeWaves.cf₀_apply hf k

theorem tc_deriv {f f' : ℝ → ℂ} (hp : Function.Periodic f Period.len)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hi : Integrable f' timeVol) (k) :
    tcoeff f' k = -Complex.I * tau k * tcoeff f k := by
  have hf : Integrable f timeVol := memLp_one_iff_integrable.mp (time_lp
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt))
  have h₁ := timeWaves.integrable_summand hi k
  have h₂ := (timeWaves.integrable_summand hf k).const_mul (-Complex.I * tau k)
  dsimp only [timeWaves] at h₁ h₂
  rw [tc_int hi, tc_int hf, ← sub_eq_zero, ← integral_const_mul, ← integral_sub h₁ h₂]
  refine zero_int ((periodic_tmode (-k)).mul hp) (fun t => ?_) (h₁.sub h₂)
  convert (mode_deriv (-k) t).mul (hd t) using 1; try rfl
  rw [conj_tmode, tau_neg, Complex.ofReal_neg]
  ring

theorem shift_lp {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hp : Function.Periodic f Period.len) {p} (hf : MemLp f p timeVol) (s) :
    MemLp (fun t => f (t+s)) p timeVol := by
  rw [← time_comp hp]
  exact hf.comp_measurePreserving ((time_mp s).comp (time_shift_mp s))

private theorem shift_int {f : ℝ → ℂ} (hp : Function.Periodic f Period.len)
    (hf : Integrable f timeVol) (s) :
    (∫ t, f (t+s) ∂timeVol) = ∫ t, f t ∂timeVol := by
  conv_lhs => rw [← time_comp hp]
  exact integral_mp ((time_mp s).comp (time_shift_mp s)) hf.1

private theorem tc_translate {f : ℝ → ℂ} (hp : Function.Periodic f Period.len)
    (hf : Integrable f timeVol) (s k) :
    tcoeff (fun t => f (t+s)) k = tchar k s * tcoeff f k := by
  have h : Integrable (fun t => conj (tmode k t) * f t) timeVol :=
    timeWaves.integrable_summand hf k
  rw [tc_int hf,
    tc_int (memLp_one_iff_integrable.mp (shift_lp hp (memLp_one_iff_integrable.mpr hf) s)),
    ← shift_int (fun t => by rw [periodic_tmode k t, hp t]) h s,
    ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun t => by
    dsimp only
    rw [conj_tmode, conj_tmode, tmode_add, ← mul_assoc, mul_left_comm,
      ← tchar_freq_add, add_neg_cancel, tchar_freq_zero, mul_one]

private theorem tc_star {f : ℝ → ℂ} (k) :
    tcoeff (star f) k = conj (tcoeff f (-k)) := by
  rw [tcoeff, cf₀_def, cf₀_def, ← Complex.star_def, ← hintegral_star]
  exact congrArg _ (funext fun t => by simp [timeWaves])

private theorem realizes {f : ℝ → ℂ} (hp : Function.Periodic f Period.len)
    (hf : MemLp f 2 timeVol) {t} (hc : ContinuousAt f t) :
    ttoFn (tcoeff f) t = f t := by
  refine (timeWaves.fn₀_cf₀_at hf ?_).trans (congrFun (time_comp hp) t)
  change ContinuousAt f (timeWrap t)
  obtain ⟨n,hn⟩ := time_offset t
  rw [← hn] at hc
  rw [← show f ∘ (· + n • Period.len) = f from funext (hp.zsmul n)]
  exact ContinuousAt.comp (f := fun t => t + n • Period.len) hc (by fun_prop)

/-! ### Averages and differentiable multipliers -/

open Metric

private theorem ball_len (x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r ≤ timeVol.real (closedBall (timeWrap x) r) := by
  have h := time_wrap x
  filter_upwards [Ioc_mem_nhdsGT h.1] with r hr
  rw [timeVol, Measure.real, Measure.restrict_apply measurableSet_closedBall,
    Real.closedBall_eq_Icc]
  have hm := measure_mono (μ := volume) (show Ioc (timeWrap x - r) (timeWrap x) ⊆
      Icc (timeWrap x - r) (timeWrap x + r) ∩ Ioc 0 Period.len from
    fun _ hy => ⟨⟨hy.1.le, hy.2.trans (le_add_of_nonneg_right hr.1.le)⟩,
      (sub_nonneg.mpr hr.2).trans_lt hy.1, hy.2.trans h.2⟩)
  rw [Real.volume_Ioc, sub_sub_cancel] at hm
  exact (ENNReal.ofReal_le_iff_le_toReal
    ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne).mp hm

private theorem realizes_mul {f a : ℝ → ℂ} (hf : MemLp f 2 timeVol)
    (hp : Function.Periodic a Period.len) (ha : Differentiable ℝ a) (t) :
    ttoFn (tcoeff (a*f)) t = a t * ttoFn (tcoeff f) t := by
  rw [← smul_eq_mul (a t), ← Pi.smul_apply, ← map_smul, ← map_smul, ← sub_eq_zero,
    ← Pi.sub_apply, ← map_sub, ← map_sub, ttoFn, tcoeff]
  let g := a*f - a t • f
  have hg : MemLp g 2 timeVol := ((time_lp ha.continuous (p := ⊤)).mul hf).sub (hf.const_smul _)
  rw [timeWaves.fn₀_cf₀ hg]
  apply smallLim_eq
  let x := timeWrap t
  obtain ⟨C,hC,ho⟩ := (ha x).isBigO_sub.exists_pos
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp ho.bound
  change Tendsto (fun r => ⨍ y in closedBall x r, g y ∂timeVol) _ _
  simp_rw [setAverage_eq, ← integral_indicator measurableSet_closedBall, ← integral_smul]
  rw [← show (∫ _y, (0:ℂ) ∂timeVol) = 0 from by simp]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun _ => (hg.aestronglyMeasurable.indicator measurableSet_closedBall).const_smul _) ?_
    ((hf.integrable (by norm_num)).norm.const_mul C) ?_
  · filter_upwards [Ioc_mem_nhdsGT hδ, ball_len t] with r hr hl
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ closedBall x r
    · have hc := hd (closedBall_subset_closedBall hr.2 hy)
      have hlt : 0 < timeVol.real (closedBall x r) := hr.1.trans_le hl
      rw [indicator_of_mem hy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlt.le),
        inv_mul_le_iff₀ hlt]
      simp only [g, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      rw [← sub_mul, norm_mul, ← mul_assoc, mul_comm (timeVol.real _),
        ← show a x = a t from congrFun (time_comp hp) t]
      gcongr
      exact hc.trans (mul_le_mul_of_nonneg_left
        (by rw [← dist_eq_norm]; exact (mem_closedBall.mp hy).trans hl) hC.le)
    · rw [indicator_of_notMem hy, smul_zero, norm_zero]; positivity
  · filter_upwards [show ∀ᵐ y ∂timeVol, y ≠ x from by rw [ae_iff,timeVol]; simp] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr hy)] with r hr
    rw [indicator_of_notMem (show y ∉ closedBall x r from not_le.mpr hr.2), smul_zero]

private theorem fn_deriv {u} (hu : Fits (tFreq 2) u) (t) :
    HasDerivAt (ttoFn u) (ttoFn (fun k => -Complex.I * tau k * u k) t) t := by
  let v k := -Complex.I * tau k * u k
  have hu' := hu.self.wmono (tFreq.mono (show (1:ℝ) ≤ 2 by norm_num))
  have hv : Fits (tFreq 1) v := by
    refine (hu.self.dom (fun k => ?_)).fits
    simp only [v, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, SobWt.apply, Real.rpow_one, Real.rpow_two, sq, mul_assoc]
    have := tFreq.freq_pos k
    gcongr
    exact abs_tau_le _
  rw [show ttoFn u = (fun t => ∑' k, timeWaves.mode k t * u k) from
    funext fun t => (tUnity.series hu'.fits t).tsum_eq.symm]
  change HasDerivAt _ (timeWaves.fn₀ v t) t
  rw [← (tUnity.series hv t).tsum_eq]
  refine hasDerivAt_tsum (g' := fun k t => timeWaves.mode k t * v k)
    (tUnity.series hv t).summable.norm (fun k s => ?_) (fun k s => ?_)
      (tUnity.series hu'.fits t).summable t
  · convert (mode_deriv k s).mul_const (u k) using 1 <;> try rfl
    dsimp [v,timeWaves]
    ring
  · simp [timeWaves,tmode]

end

theorem scalar : Time.Scalar where
  memLp_timeVol := time_lp
  time_ae := time_ae_all
  time_memLp := time_lp_all
  time_integral hp _ := time_integral_all hp
  timeWrap_ae := Modes.Cell.fixed (w := timeWaves)
  tchar_deriv := char_deriv
  tmode_deriv := mode_deriv
  contDiff_tchar := char_smooth
  contDiff_tmode := mode_smooth
  tcoeff_tmode := timeWaves.cf₀_mode
  ttoFn_unit k := by
    funext t
    rw [← timeWaves.cf₀_mode k]
    exact realizes (periodic_tmode k) (timeWaves.memLp_mode k)
      (mode_smooth k).continuous.continuousAt
  tcoeff_congr := timeWaves.cf₀_congr
  tcoeff_apply := tc_int
  fits_tcoeff := timeWaves.fits_cf₀
  wnorm_tcoeff_sq := timeWaves.wnorm_cf₀_sq
  pair_tcoeff := timeWaves.pair_cf₀
  tcoeff_deriv hp _ hd hi := tc_deriv hp hd hi
  tcoeff_star := tc_star
  tcoeff_shift := tc_translate
  tcoeff_modulate l k := tc_shift _ k l
  ttoFn_tcoeff_ae := timeWaves.fn₀_cf₀_ae
  ttoFn_tcoeff_at := realizes
  ttoFn_tcoeff hp hc := funext fun _ => realizes hp (time_lp hc) hc.continuousAt
  ttoFn_tcoeff_mul hf _ hp ha := realizes_mul hf hp ha
  tcoeff_ttoFn hu := (timeWaves.rep₀ hu).2
  memLp_ttoFn hu := (timeWaves.rep₀ hu).1
  continuous_ttoFn := tUnity.cont₀
  hasSum_ttoFn := tUnity.series
  norm_ttoFn_le hu t := by
    rw [ttoFn, tUnity.fn₀ hu]
    exact ((tUnity.dual t).pair_le hu.self).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (wnorm_nonneg ..))
  ttoFn_deriv := fn_deriv
  ttoFn_star hu := by
    obtain ⟨f,hf,rfl⟩ := timeWaves.cf₀_onto hu
    rw [← (show timeWaves.cf₀ (star f) = (fun k => conj (timeWaves.cf₀ f (-k))) from funext tc_star)]
    funext x
    rw [Pi.star_apply, ttoFn, timeWaves.fn₀_cf₀ hf.star, timeWaves.fn₀_cf₀ hf, ← smallLim_star]
    exact congrArg _ (funext fun r => by simp [average_eq, integral_conj])

/-! ## Temporal evaluation -/

section
variable [Period]

theorem char_sub (k) (s t) :
    ‖tchar k s - tchar k t‖ * (1 + |tau k| * |s-t|) ≤ 3 * |tau k| * |s-t| := by
  have h₁ : ‖tchar k s - tchar k t‖ ≤ |tau k| * ‖s-t‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (char_deriv k x).hasDerivWithinAt) (fun _ _ => by simp) (convex_univ)
      (mem_univ _) (mem_univ _)
  rw [Real.norm_eq_abs] at h₁
  have h₂ : ‖tchar k s - tchar k t‖ ≤ 2 := (norm_sub_le ..).trans (by simp; norm_num)
  nlinarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ |tau k| * |s-t| by positivity)]

theorem delta_sub (s t) :
    Ball (tFreq 1)⁻¹ (timeWaves.delta s - timeWaves.delta t) (8 * √|s-t|) := by
  obtain rfl | h := eq_or_ne s t
  · rw [sub_self]; exact .zero_of_nonneg (by positivity)
  have hd := abs_pos.mpr (sub_ne_zero.mpr h)
  rcases le_total 1 |s-t| with h₁ | h₁
  · exact ((tUnity.dual s).sub (tUnity.dual t)).mono
      (by nlinarith [Real.one_le_sqrt.mpr h₁])
  have hp : 1 ≤ |s-t|⁻¹ := (one_le_inv₀ hd).mpr h₁
  refine (((time_unif hp).dual s).dom_mul (c := 3 * |s-t|) (by positivity) ?_).mono ?_
  · intro k
    simp only [Wt.inv_apply, SobWt.one, Pi.sub_apply, Modes.delta, timeWaves, ← map_sub,
      Complex.norm_conj, tmode, ← sub_div, norm_div, norm_tchar, timeCost, div_inv_eq_mul]
    have := tFreq.freq_pos k
    have := norm_pos_iff.mpr lenRoot_ne
    field_simp
    rw [mul_comm |s-t| _, mul_comm _ 3]
    refine (char_sub k s t).trans ?_
    gcongr; exact abs_tau_le _
  · rw [Real.sqrt_inv]
    field_simp
    rw [Real.sq_sqrt hd.le]
    linarith

variable {w : Wt I} {u : TField I} {z : Wt ℤ}

section
omit [Period]

theorem time_weight (hu : Ball (tspread w * z.fiber) u A) :
    Ball z.fiber (weightOp (tspread w) u) A := by
  rwa [ball_weightOp_iff, mul_comm]

theorem time_weight_pr (i) (w : Wt I) (u : TField I) :
    pr i (weightOp (tspread w) u) = (w i : ℂ) • pr i u := rfl

theorem time_fits_pr (hu : Fits (tspread w * z.fiber) u) (i) : Fits z (pr i u) := by
  have h := (((time_weight hu.self).pr i).smul ((w i : ℂ)⁻¹)).fits
  rwa [time_weight_pr, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (w.ne_zero i)),
    one_smul] at h

private theorem time_bd {v : TField I} {C}
    (hu : Ball z.fiber v A)
    (hC : 0 ≤ C) (out : Arr I)
    (h : ∀ i, ‖(w i : ℂ) • out i‖ ≤ C * wnorm z (pr i v)) :
    Ball w out (C * A) :=
  hu.pr_norms.dom_mul hC fun i => by
    simpa [norm_smul, abs_of_pos (w.pos i), abs_of_nonneg (wnorm_nonneg ..)] using h i

end

private theorem eval_bd {C} (h : timeWaves.Uniform z C)
    (hu : Ball z.fiber (weightOp (tspread w) u) A) (t) :
    Ball w (timeFn u t) (C * A) := by
  refine time_bd hu (h.dual t).nonneg _ fun i => ?_
  rw [timeFn_apply, ← Pi.smul_apply, ← map_smul, ← time_weight_pr, ttoFn,
    h.fn₀ (hu.pr i).fits]
  exact (h.dual t).pair_le (hu.pr i).fits.self

private theorem eval_basic (hu : Ball (tspread w * tSob 1) u A) (t) :
    Ball w (timeFn u t) (4 * A) :=
  (eval_bd tUnity (time_weight hu) t).mono (by have := hu.nonneg; linarith)

private theorem eval_sub (hu : Ball (tspread w * tSob 1) u A) (s t) :
    Ball w (timeFn u s - timeFn u t) (8 * √|s-t| * A) := by
  have hv := time_weight (z := tFreq 1) hu
  refine time_bd hv (by positivity) _ fun i => ?_
  simp only [Pi.sub_apply, timeFn_apply, smul_sub]
  rw [← Pi.smul_apply _ _ s, ← Pi.smul_apply _ _ t, ← map_smul, ← time_weight_pr, ttoFn,
    tUnity.fn₀ (hv.pr i).fits, tUnity.fn₀ (hv.pr i).fits, ← pair_sub_left]
  exact (delta_sub s t).pair_le (hv.pr i).fits.self

private theorem eval_cont (hu : Fits (tspread w * tSob 1) u) (t) :
    WTendsto w (timeFn u) (𝓝 t) (timeFn u t) :=
  .of_ball (by
    have hh : Continuous (fun s => 8 * √|s-t| * wnorm (tspread w * tSob 1) u) := by fun_prop
    simpa using hh.tendsto t)
    (.of_forall fun s => eval_sub hu.self s t)

omit [Period] in
theorem wt_norm {l : Filter X} {f : X → Arr I} {a}
    (h : WTendsto w f l a) (ha : Fits w a) :
    Tendsto (fun x => wnorm w (f x)) l (𝓝 (wnorm w a)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h _ (half_pos hε)] with x hx
  have hi := hx.add ha.self
  rw [sub_add_cancel] at hi
  have hj := hi.fits.self.sub hx
  rw [sub_sub_cancel] at hj
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [hj.wnorm_le]
  · linarith [hi.wnorm_le]

private theorem eval_norm (hu : Fits (tspread w * tSob 1) u) :
    Continuous (fun t => wnorm w (timeFn u t)) :=
  continuous_iff_continuousAt.mpr fun t => wt_norm (eval_cont hu t) (eval_basic hu.self t).fits

private theorem eval_ct (hu : Fits (tspread w * tSob 1) u) : Continuous (timeFn u) :=
  continuous_iff_continuousAt.mpr fun t => (eval_cont hu t).tendsto

end

private theorem asOne {u : TField I} {w} (hu : Fits w u) :
    Fits (tspread 1 * w) u := by simpa using hu

theorem tEval : Time.TEval where
  ball_timeFn := eval_basic
  ball_timeFn_sub := eval_sub
  ball_timeFn_scaled hp hu hv t :=
    (eval_bd (time_unif hp)
      (ball_scaled tSob 1 hp hu.weight (by rw [pow_one, Nat.cast_one]; exact time_weight (z := tFreq 1) hv)
        (fun i => timeCost_le hp i.1)) t).mono (by exact le_of_eq (by ring))
  ball_timeFn_one hu := eval_basic (by simpa using hu)
  ball_timeFn_sub_one hu := eval_sub (by simpa using hu)
  fits_timeFn hu t := (eval_basic hu.self t).fits
  wtendsto_timeFn := eval_cont
  continuous_timeFn := eval_ct
  continuous_wnorm_timeFn := eval_norm
  fits_timeFn_one hu t := (eval_basic (asOne hu).self t).fits
  wtendsto_timeFn_one hu := eval_cont (asOne hu)
  continuous_timeFn_one hu := eval_ct (asOne hu)
  continuous_wnorm_timeFn_one hu := eval_norm (asOne hu)
  hasSum_timeFn hu t p := by
    rw [timeFn_apply]
    exact tUnity.series (time_fits_pr hu p) t
  bd_timeFn _ t := ⟨by norm_num, fun hu => eval_basic hu t⟩

/-! ## Reassociation -/

section
variable {u v : CField I}

private theorem assoc_ball (w) :
    Ball w (asTime u) A ↔ Ball (w.pull (fun p => (p.1.1,p.1.2,p.2))) u A :=
  (ball_reindex_equiv (x := asTime u) (Equiv.prodAssoc ..)).symm

private theorem assoc_fit (w) :
    Fits w (asTime u) ↔ Fits (w.pull (fun p => (p.1.1,p.1.2,p.2))) u :=
  exists_congr fun _ => assoc_ball _

theorem reassoc : Time.Reassoc where
  ball_asTime w _ := assoc_ball w
  fits_asTime := assoc_fit
  pair_asTime {i u w} hu v hv := by
    have h : HasSum (fun p => conj (asTime u p) * asTime v p) (pair u v) := (Equiv.prodAssoc ℤ S3.Freq i).hasSum_iff.mp
      (Fits.hasSum_pair (x := u) (by rwa [inv_inv]) hv)
    exact (hasSum_pair h.summable).unique h

theorem assoc_norm (w) :
    wnorm w (asTime u) = wnorm (w.pull (fun p => (p.1.1,p.1.2,p.2))) u :=
  wnorm_eq fun _ => assoc_ball _

variable {w : Wt (S3.Freq × I)}

theorem assoc_spread : Ball (tspread w) (asTime u) A ↔ Ball (spread w) u A :=
  assoc_ball _

theorem assoc_spread_f : Fits (tspread w) (asTime u) ↔ Fits (spread w) u :=
  assoc_fit _

variable [Period] {s : ℝ}

theorem assoc_temp (hu : Ball (spread w * temp s) u A) :
    Ball (tspread w * tSob s) (asTime u) A :=
  (assoc_ball _).mpr hu

theorem assoc_temp_f : Fits (tspread w * tSob s) (asTime u) ↔ Fits (spread w * temp s) u :=
  assoc_fit _

theorem assoc_temp_one (hu : Ball (temp s) u A) : Ball (tSob s) (asTime u) A :=
  (assoc_ball _).mpr hu

theorem assoc_temp_one_f (hu : Fits (temp s) u) : Fits (tSob s) (asTime u) :=
  (assoc_fit _).mpr hu

end

attribute [local instance] tEval

theorem cEval : Time.CEval where
  ball_atTime hu := ball_timeFn (assoc_temp hu)
  ball_atTime_scaled hp hu hv := ball_timeFn_scaled hp (assoc_spread.mpr hu) (assoc_temp hv)
  ball_atTime_sub hu := ball_timeFn_sub (assoc_temp hu)
  ball_atTime_one hu := ball_timeFn_one (assoc_temp_one hu)
  ball_atTime_sub_one hu := ball_timeFn_sub_one (assoc_temp_one hu)
  fits_atTime hu := fits_timeFn (assoc_temp_f.mpr hu)
  fits_atTime_one hu := fits_timeFn_one (assoc_temp_one_f hu)
  wtendsto_atTime hu := wtendsto_timeFn (assoc_temp_f.mpr hu)
  wtendsto_atTime_one hu := wtendsto_timeFn_one (assoc_temp_one_f hu)
  continuous_atTime hu := continuous_timeFn (assoc_temp_f.mpr hu)
  continuous_atTime_one hu := continuous_timeFn_one (assoc_temp_one_f hu)
  continuous_wnorm_atTime hu := continuous_wnorm_timeFn (assoc_temp_f.mpr hu)
  continuous_wnorm_atTime_one hu := continuous_wnorm_timeFn_one (assoc_temp_one_f hu)
  hasSum_atTime hu := hasSum_timeFn (assoc_temp_f.mpr hu)
  bd_atTime _ t := ⟨by norm_num, fun hu => ball_timeFn (assoc_temp hu) t⟩

end Build

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
