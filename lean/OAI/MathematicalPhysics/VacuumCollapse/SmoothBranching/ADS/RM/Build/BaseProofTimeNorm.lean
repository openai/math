module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseProofEmbedding
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearPath
import Mathlib.MeasureTheory.Integral.DominatedConvergence

-- internal

/-!
# Time-path Parseval and differentiation

For summably many spatial coordinates we can just put together the
componentwise scalar results, taking care with absolute integrability.
For pair derivative we use path calculus from Flat Micro.

Then we prove the slicing/Parseval relations between spacetime and
spatial fields, multiplier fiber-band lemmas, slicing compatibility
with elementary operations and some instantaneous identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix
open Micro MeasureTheory Set Filter
open scoped ComplexConjugate

attribute [local instance] scalar reassoc tEval cEval

variable {I : Type} {w : Wt I}

/-! ## Componentwise analysis -/

theorem eachTheory : Time.EachTheory where
  cont hc i := memLp_timeVol (continuous_pi_iff.mp hc i)
  congr hf _ h i := (hf i).ae_eq (h.fun_comp (· i))
  add hf _ hg i := (hf i).add (hg i)
  neg hf i := (hf i).neg
  sub hf _ hg i := (hf i).sub (hg i)
  smul hf c i := (hf i).const_smul c

attribute [local instance] eachTheory

private theorem by_coeff {u : TField I} (hu : Fits (tspread w) u) : ByCoeff u :=
  time_fits_pr (w := w) (z := 1) (by simpa using hu)

section
variable [Period] {f : ℝ → Arr I}

theorem pr_time (f : ℝ → Arr I) (i) :
    pr i (timeCoeff f) = tcoeff (fun t => f t i) :=
  funext fun k => timeCoeff_apply _ (k,i)

private theorem inv_at (hp : Function.Periodic f Period.len)
    (hf : EachL2 f) {t} (hc : ContinuousAt f t) :
    timeFn (timeCoeff f) t = f t := by
  funext i
  rw [timeFn_apply, pr_time]
  exact ttoFn_tcoeff_at (hp.comp (· i)) (hf i) (continuousAt_pi.mp hc i)

private theorem inv_ae [Countable I] (hf : EachL2 f) :
    timeFn (timeCoeff f) =ᵐ[timeVol] f := by
  suffices ∀ᵐ t ∂timeVol, ∀ i, timeFn (timeCoeff f) t i = f t i from
    this.mono (fun _ => funext)
  simp only [timeFn_apply, pr_time, ae_all_iff]
  exact fun i => ttoFn_tcoeff_ae (hf i)

end

theorem tSlicing : Time.TSlicing where
  byCoeff_of_fits := by_coeff
  byCoeff_of_one := by_coeff (w := 1)
  add hu hv i := (hu i).add (hv i)
  smul hu c i := (hu i).smul c
  each_timeFn hu i := by
    simp only [timeFn_apply]
    exact memLp_ttoFn (hu i)
  timeCoeff_timeFn hu := by
    funext p
    simp only [timeCoeff_apply, timeFn_apply, tcoeff_ttoFn (hu _)]
    rfl
  timeCoeff_congr h := by
    funext p
    rw [timeCoeff_apply, timeCoeff_apply]
    exact congrFun (tcoeff_congr (h.fun_comp (· p.2))) _
  byCoeff_timeCoeff hf i := by rw [pr_time]; exact fits_tcoeff (hf i)
  timeFn_timeCoeff_at := inv_at
  timeFn_timeCoeff hp hc := funext fun _ => inv_at hp (.cont hc) hc.continuousAt
  timeFn_timeCoeff_ae := inv_ae
  timeFn_timeCoeff_ae_per hp hf := time_ae (fun t => by rw [timeFn_per, hp]) (inv_ae hf)

attribute [local instance] tSlicing

private theorem slice {u : CField I} (h : Sliceable u) : ByCoeff (asTime u) := h

theorem cSlicing : Time.CSlicing where
  sliceable_of_fits hu := byCoeff_of_fits (assoc_spread_f.mpr hu)
  sliceable_of_one hu := byCoeff_of_fits (assoc_spread_f (w := 1) |>.mpr hu)
  add hu hv := (slice hu).add (slice hv)
  smul hu c := (slice hu).smul c
  each_atTime hu := each_timeFn (slice hu)
  byTime_atTime hu := asTime.injective (timeCoeff_timeFn (slice hu))
  byTime_congr h := asTime.injective (timeCoeff_congr h)
  sliceable_byTime hf := byCoeff_timeCoeff hf
  atTime_byTime_ae hf := timeFn_timeCoeff_ae hf
  atTime_byTime_ae_per hp hf := timeFn_timeCoeff_ae_per hp hf
  atTime_byTime hp hc := timeFn_timeCoeff hp hc
  atTime_byTime_at hp hf := timeFn_timeCoeff_at hp hf

attribute [local instance] cSlicing

/-! ## Parseval -/

private def ene (w : Wt I) (x : Arr I) : ENNReal :=
  ∑' i, ENNReal.ofReal ((w i * ‖x i‖)^2)

private theorem ene_val {x : Arr I} (hx : Fits w x) :
    ene w x = ENNReal.ofReal (wnorm w x ^ 2) := by
  rw [← hx.energy.tsum_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hx.summable_sq).symm

private theorem ene_fin {x : Arr I} : ene w x < ⊤ ↔ Fits w x := by
  constructor
  · intro h
    simpa [fits_iff, ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h.ne
  · intro hx
    rw [ene_val hx]
    exact ENNReal.ofReal_lt_top

section
variable [Period] {f g : ℝ → Arr I}

private theorem ene_int (hf : EachL2 f) (i) :
    Integrable (fun t => (w i * ‖f t i‖)^2) timeVol := by
  simp_rw [mul_pow]
  apply Integrable.const_mul
  apply MemLp.integrable_norm_pow _ (by decide)
  simpa using hf i

private theorem ene_meas (hf : EachL2 f) (i) :
    AEMeasurable (fun t => ENNReal.ofReal ((w i * ‖f t i‖)^2)) timeVol :=
  (ene_int hf i).aemeasurable.ennreal_ofReal

variable [Countable I]

private theorem parse (w : Wt I) (hf : EachL2 f) :
    ene (tspread w) (timeCoeff f) = ∫⁻ t, ene w (f t) ∂timeVol := by
  unfold ene
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm, lintegral_tsum (ene_meas hf)]
  refine tsum_congr fun i => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (ene_int hf i) (.of_forall fun _ => sq_nonneg _)]
  simp only [tspread_apply, timeCoeff_apply, mul_pow]
  rw [integral_const_mul, ← wnorm_tcoeff_sq (hf i)]
  have h := (fits_tcoeff (hf i)).energy.mul_left (w i ^ 2)
  simp only [Wt.one_apply, one_mul] at h
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable]

private theorem tl_of_fit (hf : EachL2 f) (h : Fits (tspread w) (timeCoeff f)) : TL2 w f := by
  have he := ene_fin.mpr h
  rw [parse w hf] at he
  have hm : AEMeasurable (fun t => ene w (f t)) timeVol := .tsum (ene_meas hf)
  have ha := (ae_lt_top' hm he.ne).mono fun _ => ene_fin.mp
  refine ⟨hf, ha, (integrable_toReal_of_lintegral_ne_top hm he.ne).congr ?_⟩
  filter_upwards [ha] with t ht
  rw [ene_val ht, ENNReal.toReal_ofReal (sq_nonneg _)]

private theorem tl_val (hf : TL2 w f) :
    ene (tspread w) (timeCoeff f) = ENNReal.ofReal (∫ t, wnorm w (f t)^2 ∂timeVol) := by
  rw [parse w hf.each, ofReal_integral_eq_lintegral_ofReal hf.integrable
    (.of_forall fun _ => sq_nonneg _)]
  exact lintegral_congr_ae (hf.ae.mono fun _ => ene_val)

private theorem tl_fit (hf : TL2 w f) : Fits (tspread w) (timeCoeff f) := by
  rw [← ene_fin, tl_val hf]
  exact ENNReal.ofReal_lt_top

private theorem tl_norm (hf : TL2 w f) :
    wnorm (tspread w) (timeCoeff f) ^ 2 = ∫ t, wnorm w (f t) ^ 2 ∂timeVol := by
  have h := tl_val hf
  rwa [ene_val (tl_fit hf), ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)] at h

private theorem pair_one (hf : TL2 1 f) (hg : TL2 1 g) :
    Integrable (fun t => pair (f t) (g t)) timeVol ∧
    pair (timeCoeff f) (timeCoeff g) = ∫ t, pair (f t) (g t) ∂timeVol := by
  let B i t := ‖f t i‖^2 + ‖g t i‖^2
  have meas (i) : AEStronglyMeasurable (fun t => conj (f t i) * g t i) timeVol :=
    (hf.each i).aestronglyMeasurable.star.mul (hg.each i).aestronglyMeasurable
  have hp := (hf.ae.and hg.ae).mono fun _ h => h.1.hasSum_pair_one h.2
  have he : ∀ᵐ t ∂timeVol, HasSum (fun i => B i t) (wnorm 1 (f t)^2 + wnorm 1 (g t)^2) := by
    filter_upwards [hf.ae, hg.ae] with t h k
    simpa using h.energy.add k.energy
  have hi := hf.integrable.add hg.integrable
  have alg (x y : ℝ) : x*y ≤ x^2 + y^2 := by nlinarith [sq_nonneg (x-y)]
  constructor
  · apply hi.mono'
    · exact (AEMeasurable.tsum (fun i => (meas i).aemeasurable)).aestronglyMeasurable.congr
        (hp.mono fun _ h => h.tsum_eq)
    · filter_upwards [hf.ae, hg.ae] with t h k
      exact (h.self.pair_le_one k.self).trans (alg ..)
  apply (Fits.pair_pr (w := (1 : Wt ℤ)) _ (tl_fit hg)).unique
  · simp only [pr_time, pair_tcoeff (hf.each _) (hg.each _)]
    refine hasSum_integral_of_dominated_convergence B meas ?_ (he.mono fun _ h => h.summable) ?_ hp
    · exact fun i => .of_forall fun t => by rw [norm_mul, Complex.norm_conj]; exact alg ..
    · exact hi.congr (he.mono fun _ h => h.tsum_eq.symm)
  · simpa using tl_fit hf

omit [Countable I] in
private theorem tl_weight (w) (f : ℝ → Arr I) :
    timeCoeff (fun t => weightOp w (f t)) = weightOp (tspread w) (timeCoeff f) := by
  funext p
  simp only [timeCoeff_apply, weightOp_apply, tspread_apply]
  exact congrFun (map_smul tcoeff (w p.2 : ℂ) (fun t => f t p.2)) _

private theorem weighted (hf : TL2 w f) : TL2 1 (fun t => weightOp w (f t)) := by
  apply tl_of_fit
  · exact fun i => (hf.each i).const_mul _
  rw [tl_weight]
  exact (tl_fit hf).weight

private theorem tl_wpair (hf : TL2 w f) (hg : TL2 w g) :
    Integrable (fun t => wpair w (f t) (g t)) timeVol ∧
    wpair (tspread w) (timeCoeff f) (timeCoeff g) = ∫ t, wpair w (f t) (g t) ∂timeVol := by
  have h := pair_one (weighted hf) (weighted hg)
  rw [tl_weight, tl_weight] at h
  exact h

private theorem tl_pair (hf : TL2 w f) (hg : TL2 w⁻¹ g) :
    Integrable (fun t => pair (f t) (g t)) timeVol ∧
    pair (timeCoeff f) (timeCoeff g) = ∫ t, pair (f t) (g t) ∂timeVol := by
  simpa only [tl_weight, tspread_inv, pair_weightOp_cancel] using
    pair_one (weighted hf) (weighted hg)

private theorem tl_ball (hf : EachL2 f) {a : ℝ → ℝ}
    (hb : ∀ᵐ t ∂timeVol, Ball w (f t) (a t)) (ha : Integrable (fun t => a t^2) timeVol) :
    TL2 w f := by
  apply tl_of_fit hf
  rw [← ene_fin, parse w hf]
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := ∫ t, a t^2 ∂timeVol))
  rw [ofReal_integral_eq_lintegral_ofReal ha (.of_forall fun _ => sq_nonneg _)]
  refine lintegral_mono_ae (hb.mono fun t h => ?_)
  rw [ene_val h.fits]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (wnorm_nonneg ..) h.wnorm_le _)

omit [Countable I] in
private theorem tl_fin (hf : EachL2 f) (h : {i | ∃ t, f t i ≠ 0}.Finite) : TL2 w f := by
  have hz (t) : ∀ i ∉ h.toFinset, f t i = 0 :=
    fun i hi => not_ne_iff.mp fun hn => hi (h.mem_toFinset.mpr ⟨_, hn⟩)
  have hfit (t) : Fits w (f t) := fits_iff.mpr (fin_energy (hz t) w).summable
  refine ⟨hf, .of_forall hfit, ?_⟩
  exact (integrable_finsetSum h.toFinset (fun i _ => ene_int hf i)).congr
    (.of_forall fun t => (fin_energy (hz t) w).unique (hfit t).energy)

private theorem tl_inv {u} (hu : Fits (tspread w) u) : TL2 w (timeFn u) :=
  tl_of_fit (each_timeFn (byCoeff_of_fits hu)) (by rwa [timeCoeff_timeFn (byCoeff_of_fits hu)])

end

theorem tL2Theory : Time.TL2Theory where
  of_ball hf hb ha := tl_ball hf hb ha
  of_bound hc A h :=
    tl_ball (.cont hc) ((ae_restrict_mem measurableSet_Ioc).mono h) (integrable_const (A^2))
  of_finite := tl_fin
  integrable_pair hf _ hg := (tl_pair hf hg).1
  integrable_wpair hf _ hg := (tl_wpair hf hg).1
  congr hf _ h := tl_of_fit (hf.each.congr h) (by rw [← timeCoeff_congr h]; exact tl_fit hf)
  add hf _ hg := tl_of_fit (hf.each.add hg.each) (by rw [map_add]; exact (tl_fit hf).add (tl_fit hg))
  neg hf := tl_of_fit hf.each.neg (by rw [map_neg]; exact (tl_fit hf).neg)
  sub hf _ hg := tl_of_fit (hf.each.sub hg.each) (by rw [map_sub]; exact (tl_fit hf).sub (tl_fit hg))
  smul hf c := tl_of_fit (hf.each.smul c) (by rw [map_smul]; exact (tl_fit hf).smul _)
  weaken hf _ h := tl_of_fit hf.each ((tl_fit hf).wmono fun p => h p.2)

attribute [local instance] tL2Theory

theorem tParseval : Time.TParseval where
  fits_timeCoeff := tl_fit
  pair_timeCoeff hf _ hg := (tl_pair hf hg).2
  wpair_timeCoeff hf _ hg := (tl_wpair hf hg).2
  wnorm_timeCoeff_sq := tl_norm
  fits_timeCoeff_iff hf := ⟨tl_of_fit hf, tl_fit⟩
  ball_timeCoeff hf _ hb ha _ hB h := by
    have ht := tl_ball hf hb ha
    apply (tl_fit ht).self.mono
    apply le_of_sq_le_sq _ hB
    rw [tl_norm ht]
    exact (integral_mono_ae ht.integrable ha (hb.mono fun _ ht =>
      pow_le_pow_left₀ (wnorm_nonneg ..) ht.wnorm_le _)).trans h
  tl2_timeFn := tl_inv
  pair_eq_timeFn hu _ hv := by
    rw [← (tl_pair (tl_inv hu) (tl_inv hv)).2,
      timeCoeff_timeFn (byCoeff_of_fits hu), timeCoeff_timeFn (byCoeff_of_fits hv)]
  wpair_eq_timeFn hu _ hv := by
    rw [← (tl_wpair (tl_inv hu) (tl_inv hv)).2,
      timeCoeff_timeFn (byCoeff_of_fits hu), timeCoeff_timeFn (byCoeff_of_fits hv)]
  wnorm_sq_eq_timeFn hu := by
    rw [← tl_norm (tl_inv hu), timeCoeff_timeFn (byCoeff_of_fits hu)]
  tl2_timeFn_one := tl_inv (w := 1)
  pair_eq_timeFn_one hu _ hv := by
    rw [← (pair_one (tl_inv hu) (tl_inv hv)).2,
      timeCoeff_timeFn (byCoeff_of_one hu), timeCoeff_timeFn (byCoeff_of_one hv)]
  wnorm_sq_eq_timeFn_one hu := by
    rw [← tl_norm (tl_inv (w := 1) hu), timeCoeff_timeFn (byCoeff_of_one hu), tspread_one]

attribute [local instance] tParseval

section
variable {u v : CField I} {z : Wt (S3.Freq × I)}

private theorem pair_assoc (hu : Fits (spread z) u) (hv : Fits (spread z⁻¹) v) :
    pair u v = pair (asTime u) (asTime v) :=
  (pair_asTime hu hv).symm

private theorem wp_assoc (hu : Fits (spread z) u) (hv : Fits (spread z) v) :
    wpair (spread z) u v = wpair (tspread z) (asTime u) (asTime v) :=
  (pair_asTime hu.weight (by rw [inv_one]; exact hv.weight)).symm

private theorem wn_assoc (z : Wt (S3.Freq × I)) :
    wnorm (spread z) u = wnorm (tspread z) (asTime u) :=
  (assoc_norm (u := u) (tspread z)).symm

private theorem fit_by [Period] [Countable I] {f} (hf : TL2 z f) :
    Fits (spread z) (byTime f) :=
  assoc_spread_f.mp (fits_timeCoeff hf)

end

theorem cParseval : Time.CParseval where
  fits_byTime := fit_by
  pair_byTime hf _ hg :=
    (pair_assoc (fit_by hf) (fit_by hg)).trans (pair_timeCoeff hf hg)
  wpair_byTime hf _ hg :=
    (wp_assoc (fit_by hf) (fit_by hg)).trans (wpair_timeCoeff hf hg)
  wnorm_byTime_sq hf := by rw [wn_assoc]; exact wnorm_timeCoeff_sq hf
  fits_byTime_iff hf := assoc_spread_f.symm.trans (fits_timeCoeff_iff hf)
  ball_byTime hf _ hb ha _ hB h := assoc_spread.mp (ball_timeCoeff hf hb ha hB h)
  tl2_atTime hu := tl2_timeFn (assoc_spread_f.mpr hu)
  pair_eq_atTime hu _ hv :=
    (pair_assoc hu hv).trans (pair_eq_timeFn (assoc_spread_f.mpr hu) (assoc_spread_f.mpr hv))
  wpair_eq_atTime hu _ hv :=
    (wp_assoc hu hv).trans (wpair_eq_timeFn (assoc_spread_f.mpr hu) (assoc_spread_f.mpr hv))
  wnorm_sq_eq_atTime hu := by rw [wn_assoc]; exact wnorm_sq_eq_timeFn (assoc_spread_f.mpr hu)
  tl2_atTime_one hu := tl2_timeFn (assoc_spread_f.mpr hu)
  pair_eq_atTime_one hu _ hv :=
    (pair_asTime hu (by rwa [inv_one])).symm.trans (pair_eq_timeFn_one
      ((fits_asTime 1).mpr hu) ((fits_asTime 1).mpr hv))
  wnorm_sq_eq_atTime_one hu := by
    rw [← spread_one, wn_assoc]
    exact wnorm_sq_eq_timeFn_one ((fits_asTime 1).mpr hu)

attribute [local instance] cParseval

/-! ## Time derivatives -/

theorem dag_imag (r : I → ℝ) :
    (MatOp.diag (fun i => -Complex.I * r i))† = -MatOp.diag (fun i => -Complex.I * r i) := by
  rw [MatOp.dag_diag, ← map_neg]
  exact congrArg MatOp.diag (funext fun i => by simp)

theorem energy_imag (w v : Wt I) (r : I → ℝ) (h : ∀ i, v i ^ 2 = 1 + r i ^ 2) :
    Energy (w * v) w (fun _ : Unit => MatOp.diag (fun i => -Complex.I * r i)) := by
  refine energy_of_block (b := id) (fun _ => Set.finite_singleton _)
    (fun _ => .diagonal _) (fun _ => dag_imag r) ?_ (fun _ _ e => congrArg _ e)
  rw [Fintype.sum_unique, MatOp.diag_mul_diag, ← MatOp.diag_one, ← map_sub, MatOp.weight_eq]
  refine congrArg MatOp.diag (funext fun i => ?_)
  rw [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Wt.mul_apply, ← sq (v i), h]
  push_cast
  linear_combination -(r i : ℂ)^2 * Complex.I_sq

theorem timeDerivTheory : Time.TimeDeriv where
  timeDeriv_apply u p := MatOp.diag_ap _ u p
  rowFin_timeDeriv := .diag _
  colFin_timeDeriv := .diag _
  dag_timeDeriv := dag_imag _
  energy_timeDeriv w := energy_imag w _ _ (fun i => by rw [tSob_apply, Real.rpow_one, tlam_sq])
  mbd_timeDeriv s := by
    rw [tSob.add]
    refine MBd.diag zero_le_one (fun i => ?_)
    rw [one_mul, Wt.mul_apply]
    gcongr
    · exact (Wt.pos ..).le
    · simpa [tSob_apply] using abs_tau_le i.1

attribute [local instance] timeDerivTheory

section
variable [Period]

private theorem diff_coeff {f g : ℝ → Arr I}
    (hp : Function.Periodic f Period.len) (hg : EachL2 g)
    (hd : ∀ t i, HasDerivAt (fun s => f s i) (g t i) t) :
    timeDeriv (timeCoeff f) = timeCoeff g := by
  funext p
  rw [timeDeriv_apply, timeCoeff_apply, timeCoeff_apply]
  exact (tcoeff_deriv (hp.comp (· p.2)) (fun t => hd t p.2)
    ((hg _).integrable (by norm_num)) _).symm

variable {u v : TField I} (hu : Fits (tspread w * tSob 2) u)
include hu

private theorem t_diff (t i) :
    HasDerivAt (fun s => timeFn u s i) (timeFn (timeDeriv u) t i) t := by
  have e : pr i (timeDeriv u) = fun k => -Complex.I * tau k * pr i u k :=
    funext fun k => timeDeriv_apply u (k,i)
  simp only [timeFn_apply, e]
  exact ttoFn_deriv (time_fits_pr hu i) t

private theorem path : PathDerivOn univ (timeFn u) (timeFn (timeDeriv u)) :=
  fun i t _ => (t_diff hu t i).hasDerivWithinAt

private theorem fit_path :
    (∀ t, Fits w (timeFn u t)) ∧ FitsOn univ w (timeFn (timeDeriv u)) := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, tSob.add, ← mul_assoc,
    (energy_timeDeriv _).fits] at hu
  exact ⟨fits_timeFn hu.1, _, fun t _ => ball_timeFn (hu.2 ()).self t⟩

private theorem t_pair (hv : Fits (tspread w⁻¹ * tSob 2) v) (t) :
    HasDerivAt (fun s => pair (timeFn u s) (timeFn v s))
      (pair (timeFn (timeDeriv u) t) (timeFn v t) +
        pair (timeFn u t) (timeFn (timeDeriv v) t)) t :=
  hasDerivWithinAt_univ.mp ((path hu).pair convex_univ (path hv)
    (by rw [inv_inv]; exact (fit_path hu).2) (fit_path hv).2 (mem_univ t)
    (by rw [inv_inv]; exact (fit_path hu).1 t) ((fit_path hv).1 t))

private theorem t_energy (t) :
    HasDerivAt (fun s => wnorm w (timeFn u s) ^ 2)
      (2 * (wpair w (timeFn u t) (timeFn (timeDeriv u) t)).re) t := by
  obtain ⟨hf, hd⟩ := fit_path hu
  have h := hasDerivWithinAt_univ.mp ((path hu).energy convex_univ hd (mem_univ t) (hf t))
  simpa only [(hf _).wpair_self, Complex.ofReal_re] using h

end

theorem tDeriv : Time.TDeriv where
  deriv_timeCoeff := diff_coeff
  fits_deriv_timeCoeff hp _ hf hg hd :=
    ((energy_timeDeriv _).fits _).mpr ⟨fits_timeCoeff hf, fun _ =>
      by rw [diff_coeff hp hg.each hd]; exact fits_timeCoeff hg⟩
  deriv_timeFn := t_diff
  deriv_pair_timeFn hu _ hv := t_pair hu hv
  deriv_wnorm_sq_timeFn := t_energy
  deriv_timeFn_one hu := t_diff (w := 1) (by simpa)
  deriv_pair_timeFn_one hu _ hv := t_pair (w := 1) (by simpa) (by simpa)
  deriv_wnorm_sq_timeFn_one hu t := by rw [← wpair_one]; exact t_energy (by simpa) t

attribute [local instance] tDeriv

theorem as_deriv [Period] (u : CField I) :
    asTime (frameOp 0 u) = timeDeriv (asTime u) :=
  funext fun p => (frameOp_zero_apply u ((p.1,p.2.1),p.2.2)).trans (timeDeriv_apply (asTime u) p).symm

private theorem at_deriv [Period] (u : CField I) :
    atTime (frameOp 0 u) = timeFn (timeDeriv (asTime u)) := by rw [← as_deriv]; rfl

theorem cDeriv : Time.CDeriv where
  deriv_byTime hp hg hd := asTime.injective (by rw [as_deriv]; exact deriv_timeCoeff hp hg hd)
  fits_deriv_byTime hp _ hf hg hd := assoc_temp_f.mp (fits_deriv_timeCoeff hp hf hg hd)
  deriv_atTime hu t i := by
    rw [at_deriv]; exact deriv_timeFn (assoc_temp_f.mpr hu) t i
  deriv_atTime_one hu t i := by
    rw [at_deriv]; exact deriv_timeFn_one (assoc_temp_one_f hu) t i
  deriv_pair_atTime hu _ hv t := by
    rw [at_deriv, at_deriv]
    exact deriv_pair_timeFn (assoc_temp_f.mpr hu) (assoc_temp_f.mpr hv) t
  deriv_pair_atTime_one hu _ hv t := by
    rw [at_deriv, at_deriv]
    exact deriv_pair_timeFn_one (assoc_temp_one_f hu) (assoc_temp_one_f hv) t
  deriv_wnorm_sq_atTime hu t := by
    rw [at_deriv]; exact deriv_wnorm_sq_timeFn (assoc_temp_f.mpr hu) t
  deriv_wnorm_sq_atTime_one hu t := by
    rw [at_deriv]; exact deriv_wnorm_sq_timeFn_one (assoc_temp_one_f hu) t

attribute [local instance] cDeriv

/-! ## Joint spatial/temporal regularity -/

section
variable [Period] {u : CField I} {A B s : ℝ}

theorem lam_add (k : CIdx) : lam k ≤ slam k.2 + tlam k.1 := by
  have := tlam_pos k.1
  have := slam_pos k.2
  apply le_of_sq_le_sq _ (by positivity)
  rw [lam_sq, add_sq, tlam_sq]
  nlinarith

private theorem joint_ball (hs : 0 ≤ s)
    (hu : Ball (cspat s) u A) (hv : Ball (temp s) u B) :
    Ball (full s) u (2 ^ s * (A+B)) := by
  refine (hu.weight.add hv.weight).dom_mul (by positivity) fun p => ?_
  have hx := (slam_pos p.1.2).le
  have hy := (tlam_pos p.1.1).le
  rw [Wt.one_apply, one_mul, Pi.add_apply, weightOp_apply, weightOp_apply,
    ← add_mul, ← Complex.ofReal_add, norm_mul, Complex.norm_real, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [full_apply, cspat_apply, temp_apply, Real.norm_of_nonneg (by positivity)]
  have hh : lam p.1 ≤ 2 * max (slam p.1.2) (tlam p.1.1) := by
    rw [two_mul]
    exact (lam_add _).trans (add_le_add (le_max_left ..) (le_max_right ..))
  refine (Real.rpow_le_rpow (lam_pos _).le hh hs).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_max hx hy hs]
  gcongr
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

private theorem joint_fit (hs : 0 ≤ s) :
    Fits (full s) u ↔ Fits (cspat s) u ∧ Fits (temp s) u :=
  ⟨fun hu => ⟨hu.wmono (cspat_le_full hs), hu.wmono (temp_le_full hs)⟩,
   fun h => (joint_ball hs h.1.self h.2.self).fits⟩

private theorem joint_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cspat (I := I) a * temp b ≤ full (a+b) := by
  rw [full.add]
  exact mul_le_mul' (cspat_le_full ha) (temp_le_full hb)

private theorem joint_at (hs : 0 ≤ s) (hu : Ball (full (s+1)) u A) (t) :
    Ball (spat s) (atTime u t) (4 * A) :=
  ball_atTime (hu.wmono (joint_mul hs zero_le_one)) t

private theorem joint_by [Countable I] {f : ℝ → SField I} {g}
    (hp : Function.Periodic f Period.len)
    (hf : TL2 (spat 1) f) (hg : TL2 1 g)
    (hd : ∀ t p, HasDerivAt (fun s => f s p) (g t p) t) :
    Fits (full 1) (byTime f) := by
  refine (joint_fit zero_le_one).mpr ⟨fits_byTime hf, ?_⟩
  simpa using fits_deriv_byTime hp (hf.weaken (spat.one_le zero_le_one)) hg hd

end

theorem joint : Time.Joint where
  fits_full_iff := joint_fit
  ball_full hs _ _ := joint_ball hs
  cspat_mul_temp_le_full := joint_mul
  ball_atTime_spat hs _ := joint_at hs
  fits_atTime_spat hs hu t := (joint_at hs hu.self t).fits
  fits_full_byTime := joint_by
  fits_full_byTime_finite {_ _ _ f} hp hs hc := by
    refine joint_by (g := fun t p => deriv (fun s => f s p) t) hp
      (.of_finite (fun p => memLp_timeVol (hc p).continuous) hs)
      (.of_finite (fun p => memLp_timeVol (hc p).continuous_deriv_one) (hs.subset ?_))
      (fun t p => ((hc p).differentiable (by simp) t).hasDerivAt)
    rintro p ⟨t, ht⟩
    by_contra hn
    have hz : (fun s => f s p) = fun _ => 0 :=
      funext fun _ => not_ne_iff.mp fun h => hn ⟨_, h⟩
    exact ht (by rw [hz]; simp)

/-! ## Physical slices -/

open Modes
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

variable {J : Type}

section
variable [BaseAPI] [PeterAPI] [Period] [Fintype I] [Fintype J]
variable {f : ESU → Arr I} {u : CField I}

omit [BaseAPI] [Fintype I] in
private theorem by_spatial' (hf : ∀ i, Integrable (fun x => f x i) cylVol) :
    byTime (fun t => scoeff (fun q => f (t,q))) = coeff f := by
  funext ⟨⟨k,l⟩,i⟩
  rw [← fiber_apply k (byTime _) (l,i), fiber_byTime, coeff, cf_def, cf₀_apply _ (hf _)]
  simp only [scoeff, cf_def]
  exact (timeWaves.integral_prod_mode spaceWaves (hf i) k l).symm

omit [BaseAPI] in
private theorem by_spatial (hf : Integrable f cylVol) :
    byTime (fun t => scoeff (fun q => f (t,q))) = coeff f :=
  by_spatial' hf.eval

private theorem tl_spatial (hf : MemLp f 2 cylVol) :
    TL2 1 (fun t => scoeff (fun q => f (t,q))) := by
  rw [← fits_byTime_iff, by_spatial (hf.integrable (by norm_num))]
  · exact fits_coeff hf
  · rintro ⟨l,i⟩
    simp only [scoeff, cf_def]
    exact spaceWaves.memLp_cf₀ (hf.eval i) l

private theorem spatial_ae (hf : MemLp f 2 cylVol) :
    ∀ᵐ t ∂timeVol, atTime (coeff f) t = scoeff (fun q => f (t,q)) := by
  rw [← by_spatial (hf.integrable (by norm_num))]
  exact atTime_byTime_ae (tl_spatial hf).each

private theorem spatial_at (hp : Per f) (hc : Continuous f) (t) :
    atTime (coeff f) t = scoeff (fun q => f (t,q)) := by
  rw [← by_spatial (memLp_one_iff_integrable.mp (cyl_lp hc)), atTime_byTime]
  · exact fun s => congrArg scoeff (funext fun q => hp (s,q))
  · refine continuous_pi fun p => ?_
    have hi (s) : Integrable (fun q => f (s,q)) area3 :=
      memLp_one_iff_integrable.mp (space_lp (hc.comp (continuous_const.prodMk continuous_id)))
    simp only [scoeff_apply (hi _)]
    rw [← Measure.restrict_univ (μ := area3)]
    exact continuous_parametric_integral_of_continuous
      (((PeterAPI.psi_cm p.1).continuous.comp continuous_snd).star.mul
        (continuous_pi_iff.mp hc p.2)) isCompact_univ

private theorem rep_at (hf : CRep u f) (hc : Continuous f) (t) :
    SRep (atTime u t) (fun q => f (t,q)) :=
  ⟨space_lp (hc.comp (continuous_const.prodMk continuous_id)), by
    rw [← hf.coeff_eq, spatial_at hf.per hc]⟩

private theorem mat_at (hu : Fits 1 u) {F : ESU → Matrix J I ℂ}
    (hF : MemLp F ⊤ cylVol) :
    ∀ᵐ t ∂timeVol, atTime (matrixOp F u) t = smatrixOp (fun q => F (t,q)) (atTime u t) := by
  obtain ⟨f,hf,rfl⟩ : ∃ f, MemLp f 2 cylVol ∧ coeff f = u := cf_onto cylWaves hu
  rw [matrixOp_coeff (hF.mono_exponent le_top) hf]
  filter_upwards [spatial_ae (mulVec_mem hF hf), spatial_ae hf,
    memLp_two_right hf, memLp_top_right hF] with t e g ht h
  rw [e, g, smatrixOp_scoeff (h.mono_exponent le_top) ht]

end

theorem physical [BaseAPI] [PeterAPI] : Time.Physical where
  byTime_scoeff := by_spatial
  tl2_scoeff := tl_spatial
  atTime_coeff_ae := spatial_ae
  atTime_coeff := spatial_at
  slice := rep_at
  slice_ae {_ _ _ u f} hf := by
    apply time_ae
    · intro t
      dsimp only
      rw [atTime_per, show (fun q => f (t + Period.len,q)) = fun q => f (t,q) from
        funext fun q => hf.per (t,q)]
    · rw [← hf.coeff_eq]
      exact ((memLp_two_right hf.memLp).and (spatial_ae hf.memLp)).mono fun _ h => ⟨h.1, h.2.symm⟩
  of_slice hu _ hp hf h := ⟨hp, hf, by
    rw [← by_spatial (hf.integrable (by norm_num)),
      byTime_congr (h.mono fun _ ht => ht.coeff_eq),
      byTime_atTime (sliceable_of_one hu)]⟩
  stoFn_atTime hu t q :=
    congrFun ((rep_at (CRep.to_fn (hu.wmono (full.one_le (by norm_num))))
      (continuous_toFn hu) t).stoFn_eq
        ((continuous_toFn hu).comp (continuous_const.prodMk continuous_id))) q
  atTime_matrixOp_ae hu _ _ _ h := mat_at hu h
  atTime_scalarOp_ae hu _ h := mat_at hu (scalar_mem h)

/-! ## Bands -/

section
variable [PeterAPI] [Period] [Fintype I] [Fintype J]
variable {f : ESU → Arr I}

private theorem fiber_spatial (hf : MemLp f 2 cylVol) (k) :
    SRep (fiber k (coeff f)) (fun q i => tcoeff (fun t => f (t,q) i) k) :=
  ⟨.of_eval fun i => timeWaves.memLp_cf₀
    ((hf.eval i).comp_measurePreserving (Measure.measurePreserving_swap (ν := timeVol))) k,
   (cf_fiber (hf.integrable (by norm_num)) k).symm⟩

variable [BaseAPI]

private theorem band_ae (hf : MemLp f 2 cylVol) {k} (h : fiber k (coeff f) = 0) (i) :
    ∀ᵐ q ∂area3, tcoeff (fun t => f (t,q) i) k = 0 := by
  have hr := fiber_spatial hf k
  rw [h] at hr
  exact (hr.ae_eq .zero).mono fun _ h => congrFun h i

private theorem vanish {F : ESU → Matrix J I ℂ} (hF : MemLp F 2 cylVol)
    (k l) (h : ∀ j i, ∀ᵐ q ∂area3, tcoeff (fun t => F (t,q) j i) (k-l) = 0) :
    fiberBlock k l (matrixOp F) = 0 := by
  rw [block_tc (hF.integrable (by norm_num)), ← map_zero smatrixOp]
  apply smatrixOp_congr
  simp only [← ae_all_iff] at h
  filter_upwards [h] with q hq
  ext j i
  simp [hq]

end

theorem tc_const (c : ℂ) [Period] (f : ℝ → ℂ) (k) :
    tcoeff (fun t => c * f t) k = c * tcoeff f k :=
  congrFun (map_smul tcoeff c f) k

theorem band [BaseAPI] [PeterAPI] : Time.Band where
  fiber_coeff := cf_fiber
  fiber_rep hf k := by rw [← hf.coeff_eq]; exact fiber_spatial hf.memLp k
  matrixOp_vanish hF k l h := vanish hF k l fun j i =>
    band_ae (.of_eval fun _ => (matrix_mem_iff.mp hF) _ _) (h i) j
  matrixOp_vanish' hF k l h := vanish hF k l fun j i =>
    band_ae (.of_eval fun _ => (matrix_mem_iff.mp hF) _ _) h (j,i)
  scalarOp_vanish hf k l h := by
    refine vanish (scalar_mem hf) k l fun j i => ?_
    filter_upwards [band_ae (.of_eval fun _ => hf) h ()] with q hq
    simp only [scalarMat_apply, mul_comm _ (unit i j), tc_const, hq, mul_zero]

/-! ## Elementary operations -/

theorem row_sum {T : MatOp I J} (j) (B : Finset I)
    (h : ∀ i ∉ B, T.get j i = 0) (x) :
    T x j = ∑ i ∈ B, T.get j i * x i := by
  simp only [MatOp.ap_eq, pair_def, MatOp.col_apply, MatOp.dag_get, starRingEnd_self_apply]
  exact hsum_eq_sum (x := fun i => T.get j i * x i) B (fun i hi => by rw [h i hi, zero_mul])

theorem row_linear {T : MatOp I J} (h : T.RowFin) {X : Type}
    (L : Arr X →ₗ[ℂ] ℂ) (f : X → Arr I) :
    (fun j => L (fun x => T (f x) j)) = T (fun i => L (fun x => f x i)) := by
  funext j
  simp only [row_sum j _ (h.row j).zero_off]
  simp only [← smul_eq_mul, ← map_smul, ← map_sum]
  exact congrArg _ (funext fun x => by rw [Finset.sum_apply]; rfl)

section
variable [Period]

private theorem by_inj (k) (v : SField I) :
    byTime (fun t => tmode k t • v) = inject k v := by
  refine fiber_ext fun l => funext fun p => ?_
  rw [fiber_byTime, fiber_apply, inject_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm _ (v p), tc_const, tcoeff_tmode]
  simp [unit_apply]

private theorem at_inj (k) (v : SField I) (t) :
    atTime (inject k v) t = tmode k t • v := by
  rw [← by_inj, atTime_byTime]
  · exact (periodic_tmode k).comp (· • v)
  · exact (contDiff_tmode k).continuous.smul continuous_const

private theorem by_bar (f : ℝ → SField I) :
    byTime (fun t => sbarOp (f t)) = barOp (byTime f) := by
  refine fiber_ext fun k => funext fun p => ?_
  simp only [fiber_barOp, sbarOp_apply, fiber_byTime, tc_const, ← tcoeff_star]
  rfl

private theorem by_shift {f : ℝ → SField I} (hp : Function.Periodic f Period.len)
    (hf : EachL2 f) (s) :
    byTime (fun t => f (t+s)) = shiftOp s (byTime f) := by
  refine fiber_ext fun k => funext fun p => ?_
  rw [fiber_byTime, fiber_shiftOp, Pi.smul_apply, fiber_byTime]
  exact tcoeff_shift (hp.comp (· p)) ((hf p).integrable (by norm_num)) s k

private theorem at_shift {u : CField I} {z} (hu : Fits (spread z * temp 1) u) (s t) :
    atTime (shiftOp s u) t = atTime u (t+s) := by
  have hs : Sliceable u := by
    apply sliceable_of_fits (w := z)
    apply hu.wmono
    exact le_mul_of_one_le_right' (temp.one_le zero_le_one)
  have eq := by_shift (atTime_per u) (each_atTime hs) s
  rw [byTime_atTime hs] at eq
  rw [← eq, atTime_byTime]
  · exact fun t => by rw [add_right_comm, atTime_per]
  · exact (continuous_atTime hu).comp (continuous_id.add continuous_const)

variable [BaseAPI]

private theorem at_row {T : SOp I J} (h : T.RowFin) (u : CField I) (t) :
    atTime (fiberOp (fun _ => T) u) t = T (atTime u t) := by
  rw [funext (atTime_apply _ _), funext (atTime_apply _ _)]
  simp only [fiber_fiberOp (T := fun _ => T) (.of_rowFin h)]
  exact row_linear h (LinearMap.proj t ∘ₗ ttoFn) (fun k => fiber k u)

end

theorem elementary [BaseAPI] : Time.Elementary where
  byTime_inject := by_inj
  atTime_inject := at_inj
  atTime_unit p t := by
    rw [← at_inj]
    classical
    have e : inject p.1.1 (unit (p.1.2, p.2)) = unit p := by
      rcases p with ⟨⟨k,l⟩,i⟩
      funext ⟨⟨_,_⟩,_⟩
      simp [inject_apply, unit_apply, ← ite_and, and_assoc]
    rw [e]
  byTime_sbarOp := by_bar
  bar hu := by
    rw [← byTime_atTime hu, ← by_bar]
    refine sliceable_byTime fun p => ?_
    simp only [sbarOp_apply]
    exact ((each_atTime hu _).star).const_mul _
  atTime_barOp hu t := by
    funext p
    simp only [atTime_apply, fiber_barOp, sbarOp_apply]
    rw [← Complex.star_def, ← Pi.star_apply, ← ttoFn_star (hu _),
      ← smul_eq_mul, ← Pi.smul_apply _ _ t, ← map_smul]
    rfl
  byTime_shift := by_shift
  atTime_shiftOp := at_shift
  atTime_shiftOp_one hu := at_shift (z := 1) (by simpa)
  byTime_rowFin h f := by
    refine fiber_ext fun k => ?_
    rw [fiber_fiberOp (.of_rowFin h), funext (fiber_byTime _ _), funext (fiber_byTime _ _)]
    exact row_linear h (LinearMap.proj k ∘ₗ tcoeff) f
  atTime_rowFin := at_row
  atTime_mirrorOp := at_row rowFin_smirrorOp
  atTime_oppositeOp := at_row (.diag _)
  atTime_frameOp_succ i u t := by rw [frameOp_succ, at_row (rowFin_sframeOp _)]

/-! ## Instantaneous operators -/

section
variable [Period]

theorem tc_conj (f : ℝ → ℂ) (k) : tcoeff (fun t => conj (f t)) k = conj (tcoeff f (-k)) :=
  tcoeff_star k

private theorem inst_col (S : ℝ → SOp I J) (p) :
    (instantOp S).col p = byTime (fun t => tmode p.1.1 t • (S t).col (p.1.2, p.2)) :=
  fiber_ext fun k => funext fun q => by
    rw [fiber_byTime, fiber_apply, MatOp.col_apply, instantOp_get, ← tc_mode]
    rfl

variable [PeterAPI] [BaseAPI]

private theorem mat_inst {F : ESU → Matrix J I ℂ}
    (h : ∀ j i, Integrable (fun x => F x j i) cylVol) :
    matrixOp F = instantOp (fun t => smatrixOp (fun q => F (t,q))) := by
  refine MatOp.ext_col fun p => ?_
  rw [inst_col, matrixOp_col, ← by_spatial']
  · refine congrArg byTime (funext fun t => ?_)
    rw [smatrixOp_col, ← map_smul]
    refine congrArg scoeff (funext fun q => funext fun j => ?_)
    simp only [cmode, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
  · exact fun _ => cylWaves.mode_mul_int (h ..) _

private theorem scalar_inst {f : ESU → ℂ} (hf : Integrable f cylVol) :
    scalarOp (I := I) f = instantOp (fun t => sscalarOp (fun q => f (t,q))) :=
  mat_inst (F := fun x => scalarMat (f x)) (fun _ _ => hf.mul_const _)

theorem toeplitz_iff (X : COp I J) :
    TimeToeplitz X ↔
      ∀ k, scalarOp (fun x => tchar k x.1) ⊚ X = X ⊚ scalarOp (fun x => tchar k x.1) := by
  have eq (k l n) :
      fiberBlock l n (scalarOp (fun x => tchar k x.1) ⊚ X) =
          fiberBlock l n (X ⊚ scalarOp (fun x => tchar k x.1)) ↔
        fiberBlock (l-k) n X = fiberBlock l (k+n) X := by
    have e : fiberBlock l n (X ⊚ scalarOp (fun x => tchar k x.1)) = fiberBlock l (k+n) X :=
      MatOp.ext fun q p => by
        rw [fiberBlock_get, fiberBlock_get, MatOp.mul_get, char_col, MatOp.ap_unit]; rfl
    have e' : fiberBlock l n (scalarOp (fun x => tchar k x.1) ⊚ X) = fiberBlock (l-k) n X :=
      MatOp.ext fun q p => by
        rw [fiberBlock_get, fiberBlock_get, scalarOp_tchar, MatOp.reindex_mul_get]
    rw [e, e']
  constructor
  · intro h k
    exact fiberBlock_ext fun l n => (eq k l n).mpr
      (by rw [h (l-k) n, h l (k+n), sub_add_eq_sub_sub])
  · intro h k l
    simpa using ((eq l k 0).mp (by rw [h l])).symm

end

theorem instant [BaseAPI] [PeterAPI] : Time.Instant where
  instantOp_col := inst_col
  instantOp_const T := MatOp.ext_col fun p => by rw [inst_col, by_inj, fiberOp_col]
  matrixOp_instant h := mat_inst (matrix_int_iff.mp h)
  scalarOp_instant := scalar_inst
  scalarOp_time {i _ f} h := by
    rw [scalar_inst (h.comp_fst _)]
    exact congrArg instantOp (funext fun t => sscalarOp_const (I := i) (f t))
  scalarOp_tchar_instantOp k S := (toeplitz_iff _).mp (fiberBlock_instantOp S) k
  instantOp_congr h := MatOp.ext fun q p => by
    rw [instantOp_get, instantOp_get, tcoeff_congr (h.mono fun _ e => by rw [e])]
  dag_instantOp S := MatOp.ext fun q p => by
    simp only [MatOp.dag_get, instantOp_get, map_mul, map_inv₀, Complex.conj_ofReal, tc_conj, neg_sub]
  barMat_instantOp S := MatOp.ext fun q p => by
    simp only [barMat, sbarMat, Signed.bars_get, instantOp_get, map_mul, map_inv₀,
      Complex.conj_ofReal, tc_const, tc_conj]
    rw [mul_left_comm, show -(q.1.1 - p.1.1) = -q.1.1 - -p.1.1 by omega]
    rfl
  shiftOp_instantOp hp hc s := MatOp.ext fun q p => by
    rw [shiftOp, shiftOp, MatOp.diag_mul_get, MatOp.mul_diag_get, instantOp_get, instantOp_get,
      tcoeff_shift (by intro t; dsimp; rw [hp]) (memLp_one_iff_integrable.mp (time_lp (hc ..)))]
    have h := tchar_freq_add (q.1.1 - p.1.1) p.1.1 s
    rw [sub_add_cancel] at h
    rw [h]
    ac_rfl
  comm_frameOp_zero_instantOp hp hd := MatOp.ext fun q p => by
    rw [frameOp_zero, frameOp_zero, MatOp.sub_get, MatOp.diag_mul_get, MatOp.mul_diag_get,
      instantOp_get, instantOp_get]
    simp only [pathDiff]
    rw [tcoeff_deriv (by intro t; dsimp; rw [hp])
      (fun t => ((hd _ _).differentiable (by simp) t).hasDerivAt)
      (memLp_one_iff_integrable.mp (time_lp (hd ..).continuous_deriv_one)),
      tau_sub, Complex.ofReal_sub]
    ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build
