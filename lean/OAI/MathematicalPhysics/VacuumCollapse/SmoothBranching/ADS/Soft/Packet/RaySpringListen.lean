module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.RaySilver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsCuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsBra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsBands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIFreight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacLantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieCurrent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieResponse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.PastSoftCapsGeoStageDuo
import Mathlib.Analysis.Normed.Group.Tannery
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.VPrice

/-!
# Unpacking packet currents
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Packet

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix PolyFamily Ultra.Grow

open RM Micro Years Ultra Action WGeo Null
open Matrix MeasureTheory
open scoped Real ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-!
## No kick on the empty resonances

Empty approximation for the angular forcing. Compare ADS
Xray and Ysoft. We unfold the approximation (`Packet.Clear`)
against a free solution. Only the current term survives. On a
ray one sees a half-period cancellation, *including* the spectral
and wall cutoffs.
-/

section

/-! ### Half-period parity -/

section
variable [JointAPI] [Period]

omit [JointAPI] in
private theorem char_of_cone {s k n} (h : coneOK 0 s k n) :
    tchar k π = (-1) ^ n := by
  rw [coneOK, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
  unfold tchar
  cases s
  · simp only [Sense.val, one_mul] at h
    rw [h, Complex.ofReal_natCast, show -Complex.I * n * π = (n : ℂ) * -(π * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
  · simp only [Sense.val, neg_one_mul, neg_eq_iff_eq_neg] at h
    rw [h, Complex.ofReal_neg, Complex.ofReal_natCast,
      show -Complex.I * -n * π = (n : ℂ) * (π * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]

theorem wave_parity {x : Wave} (hc : InCone 0 x) :
    let y := projectTT x
    shiftOp π y = -(reflectWave .inversion (reflectWave .wall y)) := by
  intro y
  rw [← (rowFin_reflectWave _).mul_ap, reflectWave_cross]
  funext i
  rw [shiftOp_apply, Pi.neg_apply, oppositeOp_apply, ← neg_mul]
  by_cases hz : y i = 0
  · rw [hz, mul_zero, mul_zero]
  congr 1
  change projectTT x i ≠ 0 at hz
  rw [← hc.fixed, ← rowFin_projectTT.mul_ap, projectTT_eq,
    coneCut, spectralCut, csp_eq, cjoint_mul] at hz
  obtain ⟨p, h, _⟩ := exists_of_ap_ne hz
  obtain ⟨ht, _, hd, k, _, hk⟩ := cjoint_support _ h
  rw [ht, hd]
  simp only [ne_eq, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_not] at hk
  rw [char_of_cone hk.2, waveFreq]
  rcases le_total k (S3.deg p.1.2) with h | h
  · rw [show S3.deg p.1.2 = k + 4 by omega, show (k+4+k)/2 + 1 = k+3 by omega,
      pow_add, pow_add]
    ring
  · rw [show (S3.deg p.1.2 + k)/2 + 1 = S3.deg p.1.2 + 3 by omega, pow_add]
    ring

theorem dispersion : opD ⊚ coneCut 0 = 0 := by
  rw [opD, coneCut, spectralCut, csp_eq, csp_eq, cjoint_mul, ← cjoint_zero]
  refine cjoint_congr fun s l d k _ => ?_
  split_ifs with h
  · have hp : 0 < (waveFreq d k : ℝ) := by unfold waveFreq; positivity
    rw [coneOK, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
    have he : |tau l| = waveFreq d k := by
      have H := congr_arg abs h
      cases s <;> simpa [Sense.val, abs_of_pos hp] using H
    rw [freeDisp, ite_eq_left hp, he, div_self hp.ne', Real.smoothTransition.one_of_one_le (by norm_num)]
    simp [h]
  · rw [mul_zero]

end

section
variable {I J : Type} [Period]

theorem shift_ap {T : COp I J} (h : ∀ {j i}, T.get j i ≠ 0 → j.1.1 = i.1.1)
    (t : ℝ) (x) :
    shiftOp t (T x) = T (shiftOp t x) := by
  funext j
  rw [shiftOp_apply]
  change (tchar j.1.1 t • T x) j = _
  rw [← T.ap_smul, ← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  by_contra hne
  obtain ⟨i, hi, hn⟩ := exists_of_ap_ne hne
  exact hn (by rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h hi, shiftOp_apply, sub_self])

theorem shift_station {s : ℝ} {T : PerOp I J} (h : Station s T) (t : ℝ) (x) :
    shiftOp t (T x) = T (shiftOp t x) := by
  obtain ⟨_, _, he⟩ := h.coherent
  rw [show T = _ from @he inferInstance]
  apply shift_ap
  intro j i hx
  contrapose! hx
  rw [fiberOp_get, ite_eq_right hx]

/-- Half-period parity passed through an operator intertwining reflections. -/
def Parity (R : Reflection → COp I I) (x : CField I) : Prop :=
  shiftOp π x = -(R .inversion (R .wall x))

theorem Parity.map {x : CField I} {R S} (h : Parity R x)
    (T : COp I J) (hs : shiftOp π (T x) = T (shiftOp π x))
    (he : ∀ r, T ⊚ R r = S r ⊚ T)
    (hr : (∀ r, (R r).ColFin) ∧ FinSupp x ∨
          T.RowFin ∧ (∀ r, (S r).RowFin)) :
    Parity S (T x) := by
  unfold Parity
  rw [hs, h, map_neg]
  rcases hr with ⟨hf, hx⟩|⟨hf, hg⟩
  · rw [← MatOp.mul_ap_finSupp ((hf _).ap hx), he,
      MatOp.mul_ap_finSupp ((hf _).ap hx),
      ← MatOp.mul_ap_finSupp hx, he, MatOp.mul_ap_finSupp hx]
  · rw [← hf.mul_ap, he, (hg _).mul_ap, ← hf.mul_ap, he, (hg _).mul_ap]

end

section
variable [JointAPI] [MirrorOK] [Period] [RawKit] [RawBasic] [RawStation]
variable [Vac] [VacBasic] [VacStation] [CutAPI]

theorem probe_parity {x : Wave} (hc : InCone 0 x) (hx : FinSupp x)
    {k : ℝ} (hk : 1 ≤ k) :
    Parity reflectConn (projectConn (cut k (freeU x))) := by
  have h1 : Parity reflectWave (projectTT x) := wave_parity hc
  have h2 : Parity reflectState (freeU x) := by
    have h := h1.map freeU (shift_station VacStation.u ..) VacBasic.u_reflect
      (.inl ⟨MirrorOK.wave.colFin, colFin_projectTT.ap hx⟩)
    rwa [← MatOp.mul_ap_finSupp hx, VacBasic.u_tt] at h

  have H := cut_laws hk
  have h3 := h2.map (cut k) (shift_ap H.time ..) H.mirror_all
    (.inr ⟨H.rowFin, MirrorOK.state.rowFin⟩)
  exact h3.map projectConn (shift_station RawStation.conn ..) RawBasic.conn_reflect
    (.inl ⟨MirrorOK.state.colFin, H.finite.ap _⟩)

end

private theorem conn_wall (q : S3) :
    viaConnMat .wall q = - viaConnMat .inversion q := by
  ext i j : 1
  simp [viaConnMat, Pack.matrix, viaConn, connSign]

section
variable [BaseAPI] [MirrorOK] [Period]

theorem Parity.visit {x} (h : Parity reflectConn x) (hx : Fits 1 x) (hc : Continuous (toFn x))
    (t : ℝ) (q : S3) :
    toFn x (t + π, -q) = toFn x (t, q) := by
  have hr := CRep.to_fn hx
  have hs : CRep (shiftOp π x) (fun p => toFn x (p.1, -p.2)) := by
    rw [h]
    convert (MirrorOK.conn.rep .inversion (MirrorOK.conn.rep .wall hr)).neg using 1
    funext p
    simp only [Pi.neg_apply, conn_wall, mulVec_neg, mulVec_mulVec, Reflection.map,
      MirrorOK.conn.fiber_inv, neg_mulVec, one_mulVec, neg_neg]
    simp only [Reflection.space, S3.mirror, inv_inv]
  have hn : Continuous (fun q : S3 => -q) :=
    continuous_induced_rng.mpr (continuous_subtype_val.neg)
  have h1 := hs.toFn_eq (hc.comp (continuous_fst.prodMk (hn.comp continuous_snd)))
  have h2 := (hr.shift π).toFn_eq (hc.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
  simpa only [ESU.shift, show - -q = q from Subtype.ext (neg_neg q.val)] using
    congrFun (h2.symm.trans h1) (t, -q)

end

/-! ### Window cancellation -/

open Wave.WStable in
private theorem antiphase (s : ℝ) (f : ℝ → ℂ) (hf : ∀ t, f (t+π) = -f t) :
    ∫ t, w (t-s) • f t = 0 := by
  by_cases h : Integrable (fun t => w (t-s) • f t)
  swap
  · exact integral_undef h
  let g t := Real.smoothTransition (t-s + 1/2)
    - Real.smoothTransition (t-s - π + 1/2)
  have hc : Continuous g :=
    (Real.smoothTransition.continuous.comp ((continuous_id'.sub continuous_const).add
      continuous_const)).sub
      (Real.smoothTransition.continuous.comp
        (((continuous_id'.sub continuous_const).sub continuous_const).add continuous_const))
  have he t : w (t-s) = g t + g (t+π) := by
    unfold w
    dsimp [g]
    rw [show t + π - s = t-s + π by ring, add_sub_cancel_right]
    ring
  have hn t : 0 ≤ g t := sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith [Real.pi_pos]))
  have hg t : g t ≤ w (t-s) := by rw [he]; exact le_add_of_nonneg_right (hn _)
  let F t := g t • f t
  have hi : Integrable F := by
    let r := fun t => g t / w (t-s)
    have hr : Measurable r := hc.measurable.div (smooth_w.continuous.comp
      (continuous_id'.sub continuous_const)).measurable
    have hr' t : ‖r t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hn _) (w_nonneg _))]
      exact div_le_one_of_le₀ (hg _) (w_nonneg _)
    refine (h.bdd_smul 1 hr.aestronglyMeasurable (Filter.Eventually.of_forall hr')).congr ?_

    exact Filter.Eventually.of_forall fun t => by
      change (g t / _) • (w (t-s) • f t) = g t • f t
      rw [smul_smul]
      by_cases e : w (t-s) = 0
      · rw [e, mul_zero, le_antisymm ((hg t).trans e.le) (hn t)]
      · rw [div_mul_cancel₀ _ e]
  have hF : (fun t => w (t-s) • f t) = fun t => F t - F (t+π) := by
    funext t
    rw [he, add_smul]
    dsimp only [F]
    rw [hf, smul_neg, sub_neg_eq_add]
  have hm := measurePreserving_add_right volume π
  have hi' : Integrable (fun t => F (t+π)) := (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [hF, integral_sub hi hi', hm.integral_comp (MeasurableEquiv.addRight π).measurableEmbedding,
     sub_self]

section
variable [Request] [Design] [Moment]

private theorem sign_flip (k : ℝ) (t : ℝ) (q : S3) :
    smoothSign k (t + π, -q) = -smoothSign k (t, q) := by
  have he : ESU.z (t+π, -q) = -ESU.z (t, q) := rfl
  rw [smoothSign, smoothSign, sideSign, sideSign, he, abs_neg]
  rcases lt_trichotomy (ESU.z (t, q)) 0 with h | h | h
  · rw [ite_eq_left (neg_nonneg.mpr h.le), ite_eq_right h.not_ge]; ring
  · rw [h, abs_zero, mul_zero, zero_div, Real.smoothTransition.zero_of_nonpos (by norm_num),
      mul_zero, mul_zero, neg_zero]
  · rw [ite_eq_right (neg_neg_of_pos h).not_ge, ite_eq_left h.le]; ring

omit [Request] [Design] [Moment] in
private theorem sheet_flip (north) (t : ℝ) (n : S2) :
    sheet north (t + π) n = (t + π, -(sheet north t n).2) := by
  have hp (m : S2) : S3.polar (t+π) m = -S3.polar t m := by
    apply Subtype.ext
    unfold S3.polar
    change packQ _ _ = -packQ _ _
    rw [Real.sin_add_pi, Real.cos_add_pi, neg_smul]
    ext i
    fin_cases i <;> rfl
  cases north <;> simp [sheet, hp]

variable [BaseAPI] [JointAPI] [MirrorOK] [StationAPI]
variable [RawKit] [RawBasic] [RawStation] [TieSym]
variable [Vac] [VacBasic] [VacStation] [CutAPI]

theorem current_resonance {x : Wave} (hc : InCone 0 x) (hx : FinSupp x)
    {k : ℝ} (hk : 1 ≤ k)
    (j : ℕ) (ρ : Dens) (north) :
    launch (pulse j ρ) north (testJ .clear (freeU x) k) = 0 := by
  have hw := probe_parity hc hx hk
  have hf := (cut_laws hk).finite.ap (freeU x)
  have hp := (RawStation.conn.maps 0).ap (hf.fits _)
  rw [full.zero] at hp
  have hs := continuous_toFn ((RawStation.conn.maps 3).ap (hf.fits _))
  let K := testJ .clear (freeU x) k
  have hK (n : S2) (t : ℝ) :
      K (sheet north (t+π) n) (angle north n) = -K (sheet north t n) (angle north n) := by
    rw [sheet_flip]
    dsimp only [K, testJ]
    rw [sign_flip, neg_smul, hw.visit hp hs]
    rfl
  change ∫ n : S2, (∫ t, pulse j ρ t n • K (sheet north t n) (angle north n)) ∂area2 = 0
  suffices h : ∀ n, (∫ t, pulse j ρ t n • K (sheet north t n) (angle north n)) = 0 by
    simp only [h, integral_zero]
  intro n
  simp_rw [pulse, mul_smul]
  exact antiphase _ _ fun t => by rw [hK, smul_neg]

end

/-! ### Unfolding a finite packet against regular tests -/

theorem Raw.Finite.listening [BaseAPI] {p : Raw} (hp : p.Finite)
    {W : Wt (CIdx × WaveIx)} {U : COp WaveIx Ix.State} {K : COp Ix.State Ix.State}
    (hu : MMaps W 1 U) (hur : cbarMat U = U)
    (hk : MMaps 1 1 K) (hka : cbarMat K† = K)
    {x : Wave} (hx : Fits W x) :
    cbra x (U† (p.J + K p.T)) =
      cbra p.J (U x) + cbra p.T (K (U x)) := by
  have hf : Fits 1 (p.J + K p.T) := (hp.1.fits _).add (hk.ap (hp.2.fits _))
  have hh : Fits 1⁻¹ (cbar (p.J + K p.T)) := by
    rw [inv_one, cbar]
    obtain ⟨_, hf⟩ := hf
    exact ⟨_, Signed.bar_ball _ (fun _ => rfl) hf⟩
  have h := hu.cbraLaw hx hh
  rw [← dag_cbarMat, hur] at h
  rw [← h, (hu.ap hx).cbra_comm_one hf, cbra_add_left, hp.2.cbraLaw, hka]

variable [Request] [Design]
variable [BaseAPI] [StationAPI]
variable [RawKit] [RawBasic] [RawStation] [Vac] [VacStation] [VacBasic]

theorem Raw.Finite.clear [Moment] {p : Raw} (hp : p.Finite)
    {x : Wave} (hx : Fits (full 0.5) x) :
    cbra x p.clear = cbra p.J (freeU x) + cbra p.T (opEmpty (freeU x)) := by
  have hu := VacStation.u.maps 0
  rw [zero_add, full.zero] at hu
  have hk := RawStation.k.maps 0
  rw [zero_add, full.zero] at hk
  exact hp.listening hu VacBasic.u_bar hk (by rw [RawBasic.k_dag, RawBasic.k_bar]) hx

variable [TieSym] [MirrorOK] [JointAPI] [CutAPI]

theorem Raw.Finite.silent [Moment] {p : Raw} (hp : p.Finite)
    {j : ℕ} {ρ : Dens}
    (he : ∀ v, Fits 1 v →
      cbra p.J v = ∑ k ∈ scales, ∑ north, launch (pulse j ρ) north (testJ .clear v k)) :
    coneCut 0 p.clear = 0 := by
  apply cbra_ext
  intro z hz
  rw [cbra_zero_right, hz.cbraLaw', dag_coneCut, cbarMat_coneCut]
  have hx := (colFin_coneCut 0).ap hz
  have hf := (VacStation.u.maps 0).ap (hx.fits _)
  rw [full.zero] at hf
  rw [hp.clear (hx.fits _), he _ hf]

  have he : opEmpty (freeU (coneCut 0 z)) = 0 := by
    rw [← MatOp.mul_ap_finSupp hx, VacBasic.reduction,
      MatOp.mul_ap_finSupp hx, ← MatOp.mul_ap_finSupp hz, dispersion, MatOp.zero_ap, map_zero]
  rw [he, cbra_zero_right, add_zero]
  exact Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun north _ =>
    current_resonance (inCone_coneCut ..) hx (dyads_size (Finset.mem_filter.mp hk).1).1 _ _ _

theorem Clear.silent [Scene] {j : Hy ℕ} {ρ : Hy Dens} {f : Hy Wave} (h : Clear (pulse j ρ) f) :
    Ev (coneCut 0 f = 0) := by
  obtain ⟨p, h⟩ := h
  filter_upwards [h] with _ ⟨h1, h2, h3⟩
  rw [h2, MatOp.ap_smul, h1.silent h3, smul_zero]

end

/-!
## Dyadic resolution of the connection

In pairing packets of forcing with a secular test column, we
encounter a raw test field that is merely bounded. We want to
replace the sum of frequency pieces by the original field in a
trace along a ray. Fortunately it's a connection extraction that
enters the trace. Thus we can sum the dyadic pieces absolutely,
in sup norm. Compare ADS Ysoft.
-/

section
open scoped Ultra.VPrice

open Filter
open scoped ComplexConjugate Topology
sb_fix_matrix

section Weak
variable [Period] [BaseAPI] [MirrorOK] [CutAPI]

/-- Unmirrored low pass after `n` dyads. -/
private def stepFn (n : ℕ) (x : StateField) : StateField :=
  fun i => (bumpLow (2*lam i.1 / 2^n) : ℝ) • x i

private theorem step_fit (n : ℕ) {x : StateField} (hx : Fits 1 x) :
    Fits 1 (stepFn n x) := by
  let D : COp Ix.State Ix.State := MatOp.diag fun i => bumpLow (2*lam i.1 / 2^n)
  have hd : MBd 1 1 D 1 := by
    refine MBd.diag zero_le_one fun i => ?_
    have h := bumpLow_mem (2*lam i.1 / 2^n)
    simpa [abs_of_nonneg h.1] using h.2
  have : stepFn n x = D x := by funext i; simp only [stepFn, D, MatOp.diag_ap, Complex.real_smul]
  rw [this]; exact hd.maps.ap hx

private theorem weak_step {x z : StateField} (hx : Fits 1 x) (hz : Fits 1 z) :
    Tendsto (fun n => pair z (stepFn n x)) atTop (𝓝 (pair z x)) := by
  simp_rw [← fun n => (hz.hasSum_pair_one (step_fit n hx)).tsum_eq,
    ← (hz.hasSum_pair_one hx).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (hz.hasSum_pair_one hx).summable.norm ?_
    (Eventually.of_forall fun n i => ?_)
  · intro i
    have ht : Tendsto (fun n : ℕ => 2 * lam i.1 / 2^n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))]
      with n hn
    rw [stepFn, bumpLow_eq_one hn.le, one_smul]
  · rw [norm_mul, norm_mul, stepFn, norm_smul]
    have h := bumpLow_mem (2*lam i.1 / 2^n)

    rw [Real.norm_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) h.2) (norm_nonneg _)

private theorem cut_sum (n : ℕ) (x : StateField) :
    let R := reflectState .wall
    ∑ i ∈ Finset.range n, cut (2^i) x =
      (2:ℂ)⁻¹ • (stepFn n x + R (stepFn n (R x))) := by
  intro R
  induction n with
  | zero =>
    have e (y) : stepFn 0 y = 0 := by
      funext i
      rw [stepFn, pow_zero, div_one,
        bumpLow_eq_zero (le_trans (by linarith [one_le_lam i.1]) (le_abs_self _)), zero_smul]
      rfl
    simp [e]
  | succ n ih =>
    let D : COp Ix.State Ix.State := MatOp.diag fun i => bumpBand (lam i.1 / 2^n)
    have e (y) : D y = stepFn (n+1) y - stepFn n y := by
      funext i
      simp only [D, MatOp.diag_ap, Pi.sub_apply, stepFn, bumpBand, pow_succ]
      rw [mul_div_assoc', show 2*lam i.1 / (2^n*2) = lam i.1 / 2^n by field_simp,
        ← sub_smul, Complex.real_smul]
    rw [Finset.sum_range_succ, ih]
    change _ + ((2:ℂ)⁻¹ • (D + R ⊚ D ⊚ R)) x = _
    have hR : R.RowFin := MirrorOK.state.rowFin _
    rw [MatOp.smul_ap, MatOp.add_ap, hR.mul_ap, MatOp.diag_mul_ap,
      e, e, map_sub, ← smul_add]
    congr 1; abel

private theorem weak_sum {x z : StateField} (hx : Fits 1 x) (hz : Fits 1 z) :
    Tendsto (fun n => pair z (∑ i ∈ Finset.range n, cut (2^i) x)) atTop (𝓝 (pair z x)) := by
  let R := reflectState .wall
  have hR : MMaps 1 1 R := (MirrorOK.state.mbd _).maps
  have ha := hR.dag
  rw [inv_one] at ha
  have hl (y) (hy : Fits 1 y) : pair z (R y) = pair (R† z) y :=
    hR.law' hy (by rw [inv_one]; exact hz)
  have ht := (weak_step hx hz).add (weak_step (hR.ap hx) (ha.ap hz))
  have hsq : R (R x) = x := MirrorOK.state.inv _ x
  rw [← hl _ (hR.ap hx), hsq] at ht
  have ht' := ht.const_mul (2:ℂ)⁻¹
  rw [← two_mul, inv_mul_cancel_left₀ (by norm_num)] at ht'
  refine ht'.congr fun n => ?_
  rw [cut_sum, pair_smul_right, pair_add_right, hl _ (step_fit _ (hR.ap hx))]

end Weak

section ContinuousResolution
variable [Period] [BaseAPI]

/-- A normally convergent series, identified by its coefficients. -/
private theorem sum_field {I : Type} [Fintype I]
    {x : ℕ → CField I} {X : CField I} {f : ℕ → ESU → Arr I} {b : ℕ → ℝ}
    (hf : ∀ i, CRep (x i) (f i)) (hc : ∀ i, Continuous (f i))
    (hb : Summable b) (hw : ∀ i y, ‖f i y‖ ≤ b i)
    (hx : ∀ p, Tendsto (fun n => ∑ i ∈ Finset.range n, x i p) atTop (𝓝 (X p)))
    (q : ESU) :
    HasSum (fun i => f i q) (toFn X q) := by
  let g y := ∑' i, f i y
  have hg : Continuous g := continuous_tsum hc hb hw
  have hs y : HasSum (fun i => f i y) (g y) :=
    (hb.of_norm_bounded fun i => hw i y).hasSum
  suffices hr : CRep X g by rw [hr.toFn_eq hg]; exact hs q
  have hm := memLp_cylVol hg (p := 2)

  refine ⟨fun y => tsum_congr fun i => (hf i).per y, hm, ?_⟩
  funext p
  suffices h : HasSum (fun i => x i p) (coeff g p) from
    tendsto_nhds_unique h.tendsto_sum_nat (hx p)
  simp_rw [coeff_apply (hm.integrable one_le_two),
    ← fun i => (hf i).coeff_eq,
    fun i => coeff_apply ((hf i).memLp.integrable one_le_two)]
  have hc₀ := (cm_cmode p.1).continuous
  refine hasSum_integral_of_dominated_convergence (fun i y => ‖cmode p.1 y‖ * b i) ?_ ?_
    (Eventually.of_forall fun y => hb.mul_left _) ?_ ?_
  · intro i
    exact (hc₀.star.mul ((continuous_apply p.2).comp (hc i))).aestronglyMeasurable
  · exact fun i => Eventually.of_forall fun y => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans (hw i y)) (norm_nonneg _)
  · simp_rw [tsum_mul_left]
    exact ((memLp_cylVol hc₀.norm).integrable one_le_two).mul_const _
  · exact Eventually.of_forall fun y => ((ContinuousLinearMap.proj p.2 : Arr I →L[ℂ] ℂ).hasSum (hs y)).mul_left _

variable [CutAPI] [MirrorOK] [RawKit] [RawStation] [StationAPI]

/-- The connection of one dyad. -/
def band (k : ℝ) (x : StateField) :=
  toFn (projectConn (cut k x))

theorem band_regular {k : ℝ} (hk : 1 ≤ k) (x : StateField) :
    CRep (projectConn (cut k x)) (band k x) ∧ Continuous (band k x) := by
  have h := (cut_laws hk).finite.ap x
  have hw s := (RawStation.conn.maps s).ap (h.fits _)
  exact ⟨CRep.to_fn (full.zero ▸ hw 0), continuous_toFn (hw 3)⟩

/-- Pointwise resolution. -/
theorem band_series {x : StateField} (hx : Fits 1 x) {A : ℝ}
    (hh : ∀ k : ℝ, 1 ≤ k → ∀ y, ‖band k x y‖ ≤ A/k) (y) :
    HasSum (fun i : ℕ => band (2^i) x y) (toFn (projectConn x) y) := by
  refine sum_field (fun _ => (band_regular (one_le_pow₀ one_le_two) x).1)
    (fun _ => (band_regular (one_le_pow₀ one_le_two) x).2)
    (hasSum_geometric_two.summable.mul_left A) ?_ ?_ y
  · intro i z
    simpa [div_eq_mul_inv] using hh _ (one_le_pow₀ one_le_two (n := i)) z
  · intro p
    have ht := (RawStation.conn.mono (by norm_num : (-1:ℝ) ≤ 0)).maps 0

    simp only [add_zero, full.zero] at ht
    have hu := (FinSupp.unit p).fits 1⁻¹
    have hfit := ht.dag.ap hu
    rw [inv_one] at hfit
    have hs := weak_sum hx hfit
    rw [← ht.law' hx hu, pair_unit_left] at hs
    refine hs.congr fun n => ?_
    rw [pair_sum_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ht.law' ((cut_laws (one_le_pow₀ one_le_two)).finite.ap x |>.fits _) hu, pair_unit_left]

end ContinuousResolution

section
variable [Request] [Design] [RawKit] [RawStation]

section
variable [Moment] [CutAPI]

theorem scales_series (hr : lowRadius < overflow) :
    ∃ n : ℕ, scales = (Finset.range n).image (fun i : ℕ => (2 : ℝ)^i) ∧ lowRadius < 2^n := by
  have hex : ∃ i : ℕ, lowRadius < 2^i := ⟨dyadCount, hr⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rw [scales, dyads, Finset.filter_image]
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    exact lt_of_not_ge fun hi =>
      (Nat.find_spec hex).not_ge ((pow_le_pow_right₀ one_le_two hi).trans h)
  · intro hi
    exact ⟨hi.trans_le (Nat.find_min' hex hr), le_of_not_gt (Nat.find_min hex hi)⟩

variable [BaseAPI] [MirrorOK] [StationAPI]

theorem band_resolve (hr : lowRadius < overflow) (hp : 0 < lowRadius)
    {x : StateField} (hx : Fits 1 x) {A : ℝ} (ha : 0 ≤ A)
    (hh : ∀ k : ℝ, 1 ≤ k → ∀ y, ‖band k x y‖ ≤ A/k) (y) :
    ‖∑ k ∈ scales, band k x y - toFn (projectConn x) y‖ ≤ 2*A / lowRadius := by
  obtain ⟨n, he, hn⟩ := scales_series hr
  rw [he, Finset.sum_image (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective.injOn,
    norm_sub_rev]
  rw [mul_div_assoc]
  refine HasSum.norm_le_of_bounded
    ((hasSum_nat_add_iff (f := fun i => band (2^i) x y) n).mpr ?_)
    (hasSum_geometric_two.mul_right _) ?_
  · rw [sub_add_cancel]
    exact band_series hx hh y
  · intro i
    refine (hh _ (one_le_pow₀ one_le_two) y).trans ?_
    rw [pow_add, div_pow, div_mul_div_comm, one_pow, one_mul]
    gcongr

end

/-! ### The dyadic bound from kernels -/

section
omit [Request] [Design] [RawKit] [RawStation]
theorem less_integral {X E : Type} [MeasurableSpace X] [Nonempty X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {μ : Hy (Measure X)} {f : Hy (X → E)} {g : Hy (X → ℝ)}
    (hi : Ev (Integrable g μ)) (hg : Ev (∀ x, 0 ≤ g x))
    (h : ∀ x : Hy X, ‖f x‖ ≲[b] g x) :
    ‖∫ x, f x ∂μ‖ ≲[b] ∫ x, g x ∂μ := by
  obtain ⟨C, hC, hp, he⟩ := b.uniform (fun _ => True) (fun x => ‖f x‖) g (fun x _ => h x)
  refine ⟨C, hC, hp, ?_⟩
  filter_upwards [hi, hg, he] with _ hi hg he
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (integral_nonneg hg), ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul _)
    (Eventually.of_forall fun x => by simpa [abs_of_nonneg (hg x)] using he x trivial)

variable [HPeriod] [KernelAPI]

theorem swift_sup [GeoMetric] {I J : Type} [Fintype I] [Fintype J]
    {k A : Hy ℝ} {T : Hy (COp I J)} {x : Hy (CField I)} {f : Hy (ESU → Arr I)}
    (h : Swift .cyl .base 1 k 5 T) (hk : Ev (0 < k))
    (ha : Ev (0 ≤ A))
    (hr : Ev (CRep x f))
    (hf : ∀ y : Hy ESU, ‖f y‖ ≲ A)
    (p : Hy ESU) :
    ‖toFn (T x) p‖ ≲ A := by
  let g : Hy (ESU → ℝ) := fun y =>
    k ^ Page.cyl.dim / (1 + k * cdist p y) ^ 5
  have hg : (∫ y, g y * A ∂cylVol) ≲ A := by
    simp_rw [integral_mul_const]
    have hs : (∫ y, g y ∂cylVol) ≲ 1 :=
      Page.cyl.integral_tail p hk (show 5 ≤ 5 from le_rfl)
    ugrow [hs]
  have he : Ev (toFn (T x) p = ∫ y, kernel .cyl T p y *ᵥ f y ∂cylVol) := by
    filter_upwards [h.reg, hr] with _ hk hr
    exact hk.eval_rep hr p

  have hi : ‖∫ y, kernel .cyl T p y *ᵥ f y ∂cylVol‖ ≲ A := by
    rw [← Budget.bound_base] at hg ⊢
    refine (less_integral (b := .base) (g := fun y => g y * A) (μ := cylVol)
      (f := fun y => kernel .cyl T p y *ᵥ f y) ?_ ?_ ?_).trans hg
    · filter_upwards [Page.cyl.integrable_tail p hk 5] with _ hi
      exact hi.mul_const A
    · filter_upwards [hk, ha] with _ hk ha y
      dsimp only [g]
      have := cdist_nonneg p y
      positivity
    · intro y
      have hB : ‖kernel .cyl T p y‖ ≲ g y := by
        have hb := h.bound p y
        simp only [one_mul, Budget.bound_base] at hb
        exact hb
      mvgrow [hB, hf y]
  have e : Ev (‖toFn (T x) p‖ = ‖∫ y, kernel .cyl T p y *ᵥ f y ∂cylVol‖) :=
    he.mono fun h => congrArg norm h
  ugrow [e, hi]

end

structure Resolution [Moment] (x : StateField) : Prop where
  fits : Fits 1 x
  price (k : ℝ) : 1 ≤ k → ∀ y, ‖band k x y‖ ≤ M⁻¹ / k
  error (y : ESU) : ‖∑ k ∈ scales, band k x y - toFn (projectConn x) y‖ ≤ M ^ 10

variable [Scene] [CutAPI] [BaseAPI] [MirrorOK] [StationAPI]
variable [KernelAPI] [GeoMetric]
variable [KitSym] [BandsAPI] [ExtractionBandsAPI]

theorem resolution {x : Hy StateField} {f : Hy (ESU → Arr Ix.State)}
    (hr : Ev (CRep x f))
    (hf : ∀ y : Hy ESU, ‖f y‖ ≲ M ^ (-0.5 : ℝ)) :
    Ev (Resolution x) := by
  have hb : Ev (∀ k : ℝ, 1 ≤ k → ∀ y, ‖band k x y‖ ≤ M⁻¹ / k) := by
    refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ev_forall.mpr fun y => ?_
    have hp : Ev (0 < (k : ℝ)) := hk.mono (lt_of_lt_of_le zero_lt_one)
    have hs := swift_sup ((BandsAPI.cut hk).conn.snap 5 1).swift hp
      (.of_forall (Real.rpow_nonneg M_pos.le _)) hr hf y

    have he : Ev (‖toFn ((k • (projectConn ⊚ cut k)) x) y‖ ≤ M⁻¹) := by price [hs]
    filter_upwards [he, hk, hp] with _ he hk hp
    rw [MatOp.smul_ap, (cut_laws hk).finite.mul_ap,
      ← Complex.coe_smul, map_smul, Complex.coe_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hp.le] at he
    exact (le_div_iff₀' hp).mpr he
  have hi : Ev (lowRadius < m ^ (-10 : ℝ)) := by
    unfold lowRadius N alpha zed; price []
  have hj : Ev (2*M⁻¹ / lowRadius ≤ M ^ 10) := by
    unfold lowRadius N alpha zed; price []
  filter_upwards [hr, hb, hi, hj] with _ hr hb hi hj
  have hp : 0 < lowRadius := Real.rpow_pos_of_pos N_pos _
  exact ⟨hr.fits, hb, fun y => (band_resolve (hi.trans overflow_size.1) hp hr.fits
    (inv_nonneg.mpr M_pos.le) hb y).trans hj⟩

end

/-! ### Reading the resolution for an entry -/

variable [ReflectionAPI] [RawKit]

section Entry
variable [Period] [BaseAPI] [StagePt] [KitPt] {u : ESU → Phase}

/-- Restrict to connection fields in the phase identity. -/
theorem entry_conn (h : OnPaper u) :
    CRep (projectConn (entryData u))
      (fun p => Pack.enc Pack.packA (doublePhase u p).a) := by
  let f : ESU → Arr Ix.a := fun p i => entryZ u p (.inl i)
  have : (fun p => Pack.enc Pack.packA (doublePhase u p).a) = f := by
    funext p i; dsimp only [f, entryZ, Function.comp_apply]
    erw [Pack.enc_apply, Pack.enc_apply]; rfl
  rw [this]
  have hm : MemLp f 2 cylVol := by
    let l : Arr Ix.Phase →L[ℂ] Arr Ix.a :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inl i)
    exact l.comp_memLp' h.phase.memLp
  refine ⟨fun p => funext fun i => congrFun (h.phase.per p) _, hm, ?_⟩
  funext i
  have e : projectConn (entryData u) i =
      projectPhase (entryData u) (i.1, .inl i.2) := by rw [MatOp.ap_eq, MatOp.ap_eq]; rfl
  rw [e, ← h.phase.coeff_eq, coeff_apply (hm.integrable one_le_two),
    coeff_apply (h.phase.memLp.integrable one_le_two)]

theorem entry_north (h : OnPaper u) (he : Entry u)
    (p : ESU) (hp : 0 < ESU.z p) :
    toFn (projectConn (entryData u)) p = Pack.enc Pack.packA (u p).a := by
  rw [(entry_conn h).toFn_at]
  · rw [doublePhase, Reflection.doubled, ite_eq_left hp.le]
  have hc : Continuous (fun x => Pack.enc Pack.packA (u x).a) :=
    (Pack.enc Pack.packA).continuous_of_finiteDimensional.comp he.smooth.continuous.fst
  apply hc.continuousAt.congr
  filter_upwards [(ESU.cm_z (k := 1)).continuous.continuousAt.eventually (lt_mem_nhds hp)]
    with x hx
  rw [doublePhase, Reflection.doubled, ite_eq_left hx.le]

end Entry

section
open CEFE

private def graphValue (x : Phase × (Fin 4 → Phase)) : State :=
  (x.1, fun i j => (x.2 i).a j - sum4 (fun k => ESU.gamma i j k • x.1.a k)
                            + (ESU.A₀ i).br (x.1.a j))

private theorem graph_lin : IsLinearMap ℝ graphValue := by
  unfold graphValue Phase.a
  poly_fam

private theorem graph_eq {u : ESU → Phase} {p : ESU} (h : CmAt ESU 1 u p) :
    graph u p = graphValue (u p, fun i => Ederiv i u p) := by
  refine Prod.ext rfl (funext fun i => funext fun j => ?_)
  have e : Ederiv i (fun x => (u x).a) p = (Ederiv i u p).a :=
    frD_clm _ h (ContinuousLinearMap.fst ℝ _ _) i
  dsimp only [graph, connGrad, ED₁, graphValue]
  rw [e]

end

variable [Request] [Design] [Scene] [Stage] [Yard] [Wave.WStable.Lumen]
variable {u : Hy (ESU → Phase)} {s : Hy ℝ} {i : HCal} {c : Hy ℂ} {ψ : Hy (ℝ → ESU → ESU)}

private theorem entry_sup (h : Ev (Glow s i c u ψ)) (p : Hy ESU) :
    ‖Pack.enc Pack.state (doubleState (graph u) p)‖ ≲ M ^ (-0.5 : ℝ) := by
  have north (x : Hy ESU) (hx : Ev (0 ≤ ESU.z x)) :
      ‖Pack.enc Pack.state (graph u x)‖ ≲ M ^ (-0.5 : ℝ) := by
    let L := (Pack.enc Pack.state ∘ₗ graph_lin.mk' _).toContinuousLinearMap
    have hh : Ev (‖Pack.enc Pack.state (graph u x)‖ ≤ ‖L‖ * M ^ (-0.021 : ℝ)) := by
      filter_upwards [h, hx] with _ h hx
      rw [graph_eq (h.entry.smooth.cmAt.of_le (by norm_num))]
      refine L.le_opNorm_of_le ?_
      rw [Prod.norm_def]
      refine max_le (h.price x hx [] (by decide)) ?_
      exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg M_pos.le _)).mpr fun i =>
        h.price x hx [i] (by simp)
    price [hh]
  by_cases hp : Ev (0 ≤ ESU.z p)
  · have e : Ev (‖Pack.enc Pack.state (doubleState (graph u) p)‖ =
        ‖Pack.enc Pack.state (graph u p)‖) :=
      hp.mono fun hp => by rw [doubleState, Reflection.doubled, ite_eq_left hp]
    ugrow [e, north p hp]
  · rw [← ev_not] at hp
    have hw := ReflectionAPI.viaState_unit .wall
    have hc : Continuous (viaStateMat .wall) :=
      (ReflectionAPI.swing hw).smooth.continuous
    have hb : ‖viaStateMat .wall p.2‖ ≲ 1 := by
      obtain ⟨C, hC⟩ := (isCompact_range hc.norm).bddAbove
      have h : Ev (‖viaStateMat .wall p.2‖ ≤ C) := .of_forall (hC (Set.mem_range_self _))
      ugrow [h]
    have hx : Ev (0 ≤ ESU.z (Reflection.wall.map p)) :=
      hp.mono fun h => by rw [ReflectionAPI.map_z, connSign, neg_one_mul]; exact neg_nonneg.mpr (lt_of_not_ge h).le
    have e : Ev (‖Pack.enc Pack.state (doubleState (graph u) p)‖ =
        ‖viaStateMat .wall p.2 *ᵥ Pack.enc Pack.state (graph u (Reflection.wall.map p))‖) :=
      hp.mono fun h => by
        rw [doubleState, Reflection.doubled, ite_eq_right h,
          viaStateMat, Pack.matrix_mulVec_enc _ _ (hw.lin _)]
        rfl
    mvgrow [e, hb, north _ hx]

variable [FreightAPI] [RawStation] [CutAPI] [BaseAPI] [MirrorOK] [StationAPI]
variable [KernelAPI] [GeoMetric]
variable [KitSym] [BandsAPI] [ExtractionBandsAPI]

theorem entry_resolution (h : Ev (Glow s i c u ψ)) :
    Ev (Resolution (entryData u)) :=
  resolution (h.mono fun h => FreightAPI.rep h.entry) (entry_sup h)

end

/-!
## Reading the ray current

Evaluation along the radial rays pairs the connection with `jLow`.
We identify the latter as a Hamiltonian read from the solder
variation, and compare with the physical perturbation, on the
northern hemisphere.
-/

section

open WGeo.Ray Filter
open scoped Topology
sb_fix_matrix

theorem linear_read (g : Mat 4 4) (s : Sense) (ξ : V 3) :
    IsLinearMap ℝ (readReal g s ξ) where
  map_add x y := by simp only [readReal, add_mulVec, dotProduct_add, add_div]
  map_smul c x := by simp only [readReal, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]

/-- Current row with radius included. -/
def tuneRow (e : Mat 4 4) (ξ : V 3) : Arr Ix.a :=
  fun i => readReal (solderMetric e) .pos ξ (solderVar e (legDir i))

theorem tuneRow_enc (e : Mat 4 4) (ξ : V 3) (a : CEFE.Frm CEFE.TAlg) :
    tuneRow e ξ ⬝ᵥ Pack.enc Pack.packA a =
      readReal (solderMetric e) .pos ξ (solderVar e (legPart a)) := by
  have hl : IsLinearMap ℝ (fun a => solderVar e (legPart a)) := by unfold solderVar legPart; poly_fam
  let L := (linear_read (solderMetric e) .pos ξ).mk' _ ∘ₗ hl.mk' _
  change _ = Complex.ofReal (L a)
  conv_rhs => rw [← Pack.sum_vector Pack.packA a, map_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pack.enc_apply, map_smul, smul_eq_mul, Complex.ofReal_mul, mul_comm]
    rfl

section
variable {e : Mat 4 4} {ξ : V 3}

theorem tuneRow_eq [KitSym] [TieSym] (he : TieFiber e) (hx : ξ ≠ 0) :
    tuneRow e ξ = rad ξ • jLow e (rootRay (solderMetric e) .pos ξ) := by
  funext i
  rw [Pi.smul_apply, he.root_read _ hx i, show Sense.pos.val = 1 from rfl, one_mul]
  rfl

theorem tuneRow_cd (he : RootOpen (solderMetric e)) (hx : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Mat 4 4 × V 3 => tuneRow x.1 x.2) (e, ξ) := by
  have hg : ContDiff ℝ ∞ solderMetric := by unfold solderMetric; poly_fam
  refine contDiffAt_pi.mpr fun i => ?_
  have ha : ContDiff ℝ ∞ (fun E => solderVar E (legDir i)) := by unfold solderVar; poly_fam
  exact Complex.ofRealCLM.contDiff.comp_contDiffAt _ <|
    RootOpen.cd_readReal (x := (e, ξ)) (A := solderMetric ∘ Prod.fst) he .pos
      (hg.comp_contDiffAt _ contDiffAt_fst) contDiffAt_snd hx (ha.comp_contDiffAt _ contDiffAt_fst)

theorem tuneRow_smul {r : ℝ} (hr : 0 < r) :
    tuneRow e (r • ξ) = r • tuneRow e ξ := by
  funext i
  rw [Pi.smul_apply, tuneRow, readReal_smul _ _ _ _ hr, Complex.ofReal_mul, Complex.real_smul]
  rfl

private theorem unit_bound :
    ∃ B : ℝ, ∀ᶠ E in 𝓝 (1 : Mat 4 4), RootOpen (solderMetric E) ∧
    ∀ ξ : V 3, ξ ≠ 0 → rad ξ ≤ 2 → ‖tuneRow E ξ‖ ≤ B := by
  have hg : Continuous solderMetric := by unfold solderMetric; fun_prop
  have he : RootOpen (solderMetric 1) := by simpa [solderMetric] using eta_reg.base
  obtain ⟨r, hr, hg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hg.continuousAt.eventually he.eventually)
  have hc : ContinuousOn (fun x : Mat 4 4 × S2 => tuneRow x.1 x.2.1)
      (Metric.closedBall 1 r ×ˢ Set.univ) :=
    fun x hx => ((tuneRow_cd (hg hx.1) (show x.2.1 ≠ 0 from
      rad_pos_iff.mp ((show rad x.2.1 = 1 by rw [rad, x.2.2, Real.sqrt_one]).symm ▸ zero_lt_one))).continuousAt.comp
      (x := x) (f := fun x : _ × S2 => (x.1, x.2.1))
      (continuousAt_fst.prodMk (continuous_subtype_val.comp continuous_snd).continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := ((isCompact_closedBall _ _).prod isCompact_univ).exists_bound_of_continuousOn hc
  refine ⟨2*B, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds _ hr] with E h
  refine ⟨hg h, fun ξ hx hh => ?_⟩

  have hp := rad_pos_iff.mpr hx
  rw [← rad_smul_dir ξ, tuneRow_smul hp, norm_smul, Real.norm_of_nonneg hp.le]
  refine mul_le_mul hh ?_ (norm_nonneg _) (by norm_num)
  simpa [sph.toSph, hx] using hB (E, sph.toSph ξ) ⟨h, trivial⟩

end

variable [Request] [Design] [RawKit] [KitSym] [TieSym]

section Point
variable [Moment] [StagePt] [KitPt]

/-- Pointwise coefficient data. -/
structure Decodes : Prop where
  regular : Continuous (bothSolder pump)
  fibers (y) : TieFiber (bothSolder pump y)
  root (y) : RootOpen (solderMetric (bothSolder pump y))
  row (y) (ξ : V 3) : ξ ≠ 0 → rad ξ ≤ 2 → ‖tuneRow (bothSolder pump y) ξ‖ ≤ M⁻¹

/-- One dyad read off on a ray. -/
def earDyad (x : StateField) (k t : ℝ) (p : Point) :=
  sampleRay (testJ .actual x k) t p

theorem lower (h : Decodes) (x : StateField) (k t : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    let y := (t, p.1)
    earDyad x k t p = smoothSign k y • (tuneRow (bothSolder pump y) p.2 ⬝ᵥ band k x y) := by
  intro y
  rw [earDyad, sampleRay, testJ, smul_comm, ← smul_dotProduct]
  rw [tuneRow_eq (h.fibers _) hp, RayBG.dir, sph.toSph, dite_eq_left hp]
  dsimp only
  rw [SmoothBranching.dir, rootRay_smul _ _
    (inv_pos.mpr (rad_pos_iff.mpr hp))]
  rfl

open Real

/-- Fixed signed profile. -/
def profile (x : ℝ) :=
  smoothTransition (2*x-1) - smoothTransition (2*(-x)-1)

variable {k : ℝ}

section
omit [RawKit] [KitSym] [TieSym] [StagePt] [KitPt]

theorem wall_pos (hk : 1 ≤ k) : 0 < hWall k := by
  unfold hWall
  have := N_pos
  positivity

theorem sign_profile (hk : 1 ≤ k) (y : ESU) :
    smoothSign k y = profile (ESU.z y / hWall k) := by
  rw [smoothSign, sideSign, mul_div_assoc, profile]
  split
  · rename_i h
    rw [abs_of_nonneg h, one_mul, smoothTransition.zero_of_nonpos (x := 2*(-_)-1)
      (by linarith [div_nonneg h (wall_pos hk).le]), sub_zero]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h), neg_div, smoothTransition.zero_of_nonpos (x := 2*(_/_)-1)
      (by linarith [div_neg_of_neg_of_pos (lt_of_not_ge h) (wall_pos hk)]), zero_sub, neg_one_mul]

theorem smooth_sign (hk : 1 ≤ k) : Cm ESU ∞ (smoothSign k) := by
  rw [funext (sign_profile hk)]
  have h : ContDiff ℝ ∞ (fun z => profile (z / hWall k)) := by unfold profile; fun_prop
  exact ESU.cm_z.postcomp h

end

variable [CutAPI] [RawStation] [BaseAPI] [MirrorOK] [StationAPI]

theorem continuous_ear (h : Decodes) (x : StateField) (hk : 1 ≤ k)
    {X : Type} [TopologicalSpace X] {t : X → ℝ} {p : X → Point}
    (ht : Continuous t) (hp : Continuous p) (hne : ∀ u, (p u).2 ≠ 0) :
    Continuous (fun u => earDyad x k (t u) (p u)) := by
  simp_rw [fun u => lower h x k (t u) (hne u)]
  have hy := ht.prodMk hp.fst
  have hf := (h.regular.comp hy).prodMk hp.snd
  refine ((smooth_sign hk).continuous.comp hy).smul
    (Continuous.dotProduct ?_ ((band_regular hk x).2.comp hy))
  refine continuous_iff_continuousAt.mpr fun u => ?_
  apply ContinuousAt.comp (g := fun q => tuneRow q.1 q.2) _ hf.continuousAt
  exact (tuneRow_cd (h.root _) (hne u)).continuousAt

/-! ### Comparison in the northern hemisphere -/

/-- Physical read in real variables (no sign). -/
def target (u : ESU → Phase) (t : ℝ) (p : Point) : ℝ :=
  let y := (t, p.1)
  let e := bothSolder pump y
  readReal (solderMetric e) .pos p.2 (solderVar e (legPart (u y).a))

def listen (x : StateField) (t : ℝ) (p : Point) : ℂ :=
  ∑ k ∈ scales, earDyad x k t p

theorem scale_ge (h : k ∈ scales) : 1 ≤ k := by
  rw [scales, Finset.mem_filter, dyads, Finset.mem_image] at h
  obtain ⟨i, _, rfl⟩ := h.1
  exact one_le_pow₀ one_le_two

theorem inv_scales : ∑ k ∈ scales, k⁻¹ ≤ 2 := by
  rw [scales, dyads, Finset.filter_image,
    Finset.sum_image (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective.injOn]
  simp_rw [← inv_pow, ← one_div]
  exact sum_le_hasSum _ (fun i _ => by positivity) hasSum_geometric_two

variable [ReflectionAPI]

def leak (x : StateField) (y : ESU) : Arr Ix.a :=
  ∑ k ∈ scales, smoothSign k y • band k x y - toFn (projectConn x) y

theorem difference (h : Decodes) {u : ESU → Phase} (he : Entry u) (ho : OnPaper u)
    {t : ℝ} {p : Point} (hp : p.2 ≠ 0) (hn : 0 < ESU.z (t, p.1)) :
    listen (entryData u) t p - target u t p =
      tuneRow (bothSolder pump (t, p.1)) p.2 ⬝ᵥ leak (entryData u) (t, p.1) := by
  rw [listen, leak, dotProduct_sub, entry_north ho he _ hn, tuneRow_enc, dotProduct_sum, target]
  simp_rw [fun k => lower h (entryData u) k t hp, dotProduct_smul]

theorem leak_good {x : StateField} (h : Resolution x) {y : ESU}
    (hn : 0 < ESU.z y) (hz : ∀ k, 1 ≤ k → hWall k ≤ ESU.z y) :
    ‖leak x y‖ ≤ M^10 := by
  rw [leak,
    Finset.sum_congr (g := fun k => band k x y) rfl (fun k hk => by
      have h1 := scale_ge hk
      rw [smoothSign, sideSign, ite_eq_left hn.le, abs_of_pos hn, mul_div_assoc,
        smoothTransition.one_of_one_le (by
          linarith [(one_le_div (wall_pos h1)).mpr (hz k h1)]), one_mul, one_smul])]
  exact h.error y

theorem leak_bad {x : StateField} (h : Resolution x) {y : ESU} (hn : 0 < ESU.z y) :
    ‖leak x y‖ ≤ M⁻¹*2 + M^10 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ k ∈ scales, band k x y) _).trans
    (add_le_add ?_ (h.error y))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left inv_scales (inv_nonneg.mpr M_pos.le))
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le _ fun k hk => ?_
  rw [smoothSign, sideSign, ite_eq_left hn.le, one_mul, ← show ∀ a : ℝ, (a-1) • band k x y =
    a • band k x y - band k x y from fun a => by rw [sub_smul, one_smul], norm_smul, ← div_eq_mul_inv]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h.price k (scale_ge hk) y)
  generalize 2 * |ESU.z y| / hWall k - 1 = z
  exact abs_sub_le_iff.mpr ⟨by linarith [smoothTransition.le_one z], by
    linarith [smoothTransition.nonneg z]⟩

/-! ### Mirror launches -/

open Reflection

section
omit [Request] [Design] [RawKit] [KitSym] [TieSym] [Moment] [StagePt] [KitPt] [CutAPI]
omit [RawStation] [BaseAPI] [MirrorOK] [StationAPI]

theorem mirror_rad (p : Point) : rad (mirror p).2 = rad p.2 := by
  unfold rad
  change Real.sqrt ((rot p.1 *ᵥ p.2) ⬝ᵥ (rot p.1 *ᵥ p.2)) = _
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    ReflectionAPI.rot_orth, one_mulVec]

theorem mirror_ne {p : Point} (h : p.2 ≠ 0) : (mirror p).2 ≠ 0 :=
  rad_pos_iff.mp (by rw [mirror_rad]; exact rad_pos_iff.mpr h)

theorem mirror_base (t : ℝ) (p : Point) :
    (t, (mirror p).1) = wall.map (t, p.1) := rfl

theorem rot_act (q : S3) (a ξ) :
    rot4 q *ᵥ vecT a ξ = vecT a (rot q *ᵥ ξ) := by
  rw [rot4, ESU.spatialBlock_mulVec, vecT_zero, space_vecT]

end

variable [CovarianceAPI]

private theorem mirror_solder (y : ESU) (hn : 0 < ESU.z y) :
    bothSolder pump (wall.map y) = turnSolder (wall.map y).2 (bothSolder pump y) := by
  rw [bothSolder, ReflectionAPI.map_z, connSign, neg_one_mul,
    ite_eq_right (by linarith), CovarianceAPI.otherSolder_eq, ReflectionAPI.map_inv,
    bothSolder, ite_eq_left hn.le]

variable [RayCurrentAPI]

theorem mirror_listen (h : Decodes)
    {x : StateField} (hx : reflectState .wall x = x)
    {t : ℝ} {p : Point} (hp : p.2 ≠ 0) (hn : 0 < ESU.z (t, p.1)) :
    listen x t (mirror p) = listen x t p := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := scale_ge hk
  have cx : reflectState .wall (cut k x) = cut k x := by
    rw [← (cut_laws hk).finite.mul_ap, ← (cut_laws hk).mirror, (cut_laws hk).rowFin.mul_ap, hx]
  let y : ESU := (t, p.1)
  let q := (wall.map y).2
  have hr : rot4 q = (rot4 p.1)ᵀ := ReflectionAPI.rot4_space _ _
  have ray (g) :
      rootRay (turnSolder q g) .pos (mirror p).2 =
      turnLeg q (rootRay g .pos p.2) := by
    rw [turnSolder, turnLeg, hr, transpose_transpose]
    exact rootRay_rot _ _ (ReflectionAPI.rot4_orth _) (rot_act _) _ _ _
  rw [lower h x k t (mirror_ne hp), lower h x k t hp]
  dsimp only
  rw [tuneRow_eq (h.fibers _) (mirror_ne hp), tuneRow_eq (h.fibers _) hp,
    mirror_base, mirror_solder _ hn, CovarianceAPI.metric_turn, ray, mirror_rad,
    smul_dotProduct, smul_dotProduct, band, RayCurrentAPI.wall_test _ _ _
      ((cut_laws hk).finite.ap x)]
  dsimp only
  rw [ReflectionAPI.map_inv, cx, sign_profile hk, sign_profile hk,
    ReflectionAPI.map_z, connSign, neg_one_mul, neg_div, profile, profile, neg_neg,
    ← neg_sub (Real.smoothTransition (_ * (_ / _) - _)), neg_smul, smul_neg, smul_neg, neg_neg]

/-- Quality of a read along either ray and its mirror. -/
structure Audible (x : StateField) (u : ESU → Phase) : Prop where
  southern (t : ℝ) (p : Point) : p.2 ≠ 0 → 0 < ESU.z (t, p.1) → listen x t (mirror p) = listen x t p
  error (t : ℝ) (p : Point) : p.2 ≠ 0 → rad p.2 ≤ 2 → 0 < ESU.z (t, p.1) →
    ‖listen x t p - target u t p‖ ≤ if M^10 ≤ ESU.z (t, p.1) then M^6 else M ^ (-3:ℝ)

end Point

variable [Scene] [Stage] [Kit] [StageDuo] [TieSymOK]

theorem decodes : Ev Decodes := by
  have hs (y : Hy ESU) : ‖bothSolder pump y - 1‖ ≺ 1 := by
    have h : Ev (‖bothSolder pump y - 1‖ ≤ kitSize) :=
      StageDuo.bound.mono fun h => h [] (by decide) y
    unfold kitSize at h; price [h]
  obtain ⟨B, hB⟩ := unit_bound
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hB
  have hy : Ev (∀ y, TieFiber (bothSolder pump y) ∧ dist (bothSolder pump y) 1 < r) := by
    refine ev_forall.mpr fun y => (TieSymOK.fiber (hs y)).and ?_
    simp_rw [dist_eq_norm]; ugrow [hs y, hr]
  have hb : Ev (B ≤ M⁻¹) := by price []
  filter_upwards [StageDuo.cm, hy, hb] with _ hc hy hb
  exact ⟨hc.continuous, fun y => (hy y).1, fun y => (h (hy y).2).1, fun y ξ hx he =>
    ((h (hy y).2).2 ξ hx he).trans hb⟩

theorem wall_tiny : Ev (∀ k : ℝ, 1 ≤ k → hWall k ≤ M^10) := by
  refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ?_
  unfold hWall N alpha Dwall thicken; price [hk]

variable [CutAPI] [RawStation] [BaseAPI] [MirrorOK] [StationAPI]
variable [ReflectionAPI] [CovarianceAPI] [RayCurrentAPI]

theorem audible {u : Hy (ESU → Phase)}
    (he : Ev (Entry u))
    (ho : Ev (OnPaper u))
    (hr : Ev (Resolution (entryData u))) :
    Ev (Audible (entryData u) u) := by
  have h : Ev (∀ a b : Arr Ix.a, ‖a‖ ≤ M⁻¹ →
      (‖b‖ ≤ M^10 → ‖a ⬝ᵥ b‖ ≤ M^6) ∧ (‖b‖ ≤ M⁻¹*2 + M^10 → ‖a ⬝ᵥ b‖ ≤ M ^ (-3:ℝ))) := by
    refine ev_forall.mpr fun a => ev_forall.mpr fun b => ev_imp.mpr fun ha =>
      ev_and.mpr ⟨ev_imp.mpr (fun hb => ?_), ev_imp.mpr (fun hb => ?_)⟩
    all_goals vprice [ha, hb]
  filter_upwards [decodes, h, he, ho, hr, wall_tiny] with _ hd h he ho hr hw
  refine ⟨fun _ _ => mirror_listen hd ho.data_wall, fun t p hp hb hn => ?_⟩
  rw [difference hd he ho hp hn]
  split
  · rename_i hz
    exact (h _ _ (hd.row _ _ hp hb)).1 (leak_good hr hn (fun k hk => (hw k hk).trans hz))
  · exact (h _ _ (hd.row _ _ hp hb)).2 (leak_bad hr hn)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Packet
