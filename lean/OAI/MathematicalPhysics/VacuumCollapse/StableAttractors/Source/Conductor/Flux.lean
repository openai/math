module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransport
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcElementaryODE
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Root -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Indicial -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Contact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportCovariance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransportAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel.VelocityWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthSpinBridge

-- internal

/-!
# Axial flux and transport [V] F3.1

An indicial solution, divided by leading amplitude and multiplied by
density, obeys just the Raw drift equation. This gives triangular
dynamics and exact TT transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Cyl ER Filter Topology

variable {c : Config} {r : Conductor c} {t : ℝ}

theorem runs_of_plays (h : ∀ᶠ u in 𝓝 t, r.Plays u) : r.Runs t := /-impl-/ by
  obtain ⟨g, v, m, e, d⟩ := h.self_of_nhds.usable
  have k : (c.N : ℕ∞) + 3 ≤ c.arity + 1 := by
    have := g.many
    have := g.deep
    unfold Config.arity
    exact_mod_cast show c.N + 3 ≤ 20 * c.D + 1 by omega
  exact ⟨⟨g, v, m, e.lower k, d.lower k⟩, h.mono fun _ hu => hu.slots.fst⟩

namespace Runs
open scoped EO Est
variable (h : r.Runs t)
include h

lemma valid : (r.frame t).Valid := /-impl-/ h.usable.valid

lemma temporal : Temporal (unpack (r.metric t)) := /-impl-/ h.usable.temporal

lemma temporalAt {k : ℕ∞} (hk : k ≤ c.N+3) :
    TemporalAt k (tensor r.g) (r.event t) := /-impl-/
  ⟨RootCalc.un (h.usable.reg.lower hk),
   h.usable.reg.continuousAt.eventually (temporal_eventually h.temporal)⟩

lemma frame_reg : CAt 3 r.frame t := /-impl-/ by
  refine ode_cAt (n := 2) ?_ h.motion
  have a : CAt 2 (fun p => (r.v, p)) (t, r.frame t) := by est
  exact a.thenPost (frameVel_reg h.valid r.v (h.temporalAt (by enat_omega)))

lemma event_reg : CAt 3 r.event t := /-impl-/
  FJ.event h.frame_reg.fst h.valid contDiffAt_id

lemma metric_reg : CAt 3 r.metric t := /-impl-/
  h.event_reg.thenPost (h.usable.reg.lower (by enat_omega))

lemma frame_metric : CAt 1 (fun u => (r.frame u, r.metric u)) t := /-impl-/ by
  exact CAt.lower (h.frame_reg.prodMk h.metric_reg) (by enat_omega)

theorem eventually : ∀ᶠ u in 𝓝 t, r.Runs u := /-impl-/ by
  have p : Tendsto r.pose (𝓝 t) (𝓝 (r.pose t)) := h.frame_reg.continuousAt.fst
  have v : (r.pose t).Valid := h.valid
  have e := h.event_reg.continuousAt
  have k : (c.N : ℕ∞)+3 ≠ ⊤ := by simp
  filter_upwards [p.eventually v.eventually,
    h.metric_reg.continuousAt.eventually (temporal_eventually h.temporal),
    e.eventually (h.usable.reg.ev k), e.eventually (h.usable.data.ev k),
    h.motion.eventually_nhds] with u v g d a m
  exact ⟨⟨h.usable.good, v, g, d, a⟩, m⟩

-- begin internal

private lemma greg₂ : CAt (0+2) r.g (r.event t) := h.usable.reg.lower (by enat_omega)
private lemma greg : CAt 1 r.g (r.event t) := h.greg₂.lower (by enat_omega)

private lemma aux : CAt (0+1) r.f.a (r.event t) := by
  have eh : CAt (0+1) r.f.data (r.event t) := h.usable.data.lower (by enat_omega)
  change CAt (0+1) (fun x => (r.f.data x).a) _
  unfold Data.a; est

-- end internal

theorem cont_mu : CAt 0 r.mu t := /-impl-/ by
  have d : CAt 0 (deriv r.event) t :=
    (h.event_reg.fderiv_c (by enat_omega)).clm_apply contDiffAt_const
  have a : CAt 0 (fun u => r.f.a (r.event u)) t :=
    (h.event_reg.lower (by enat_omega)).thenPost (h.aux.lower (by enat_omega))
  unfold mu Raw.z
  est

theorem cont_shift : CAt 0 r.shift t := /-impl-/ by
  have := h.cont_mu
  unfold shift
  est

theorem density_pos : 0 < r.density t := /-impl-/
  Frame.density_pos h.valid h.temporal

theorem density_reg : CAt 1 r.density t := /-impl-/
  h.frame_metric.thenPost ((Frame.smooth_density h.valid h.temporal).lower le_top)

theorem cov_reg : CAt 1 r.cov t := /-impl-/
  h.frame_metric.thenPost ((Frame.smooth_cov h.valid h.temporal).lower le_top)

theorem screen_reg : CAt 1 r.screen t := /-impl-/
  h.frame_metric.thenPost ((Frame.smooth_screen h.valid h.temporal).lower le_top)

/-! ## Ray motion and Hamiltonian transport -/

local notation "U" => invTen (r.metric t)
local notation "P" => grad4 r.g (r.event t)
local notation "a" => r.f.a (r.event t)
local notation "C" => r.f.C r.g (r.event t)
local notation "σ" => (Raw.mv U (r.cov t) 0)⁻¹

-- begin internal
/- Correct the ray momentum to remove the radial speed. -/

private def boost (r : Conductor c) (t u : ℝ) := Real.exp (-r.v.κ*(u-t))
private def path (r : Conductor c) (t u : ℝ) : Ray.Phase 3 :=
  let z := (r.pose u).ray
  (z.1, boost r t u • z.2)

omit h in
private lemma boost_one : boost r t t = 1 := by simp [boost]

omit h in
private lemma boost_der : HasDerivAt (boost r t) (-r.v.κ) t := by
  unfold boost
  simpa using (((hasDerivAt_id' t).sub_const t).const_mul (-r.v.κ)).exp

omit h in
private lemma path_init : path r t t = (r.pose t).ray := by simp [path, boost_one]

private lemma along : Ray.AlongAt (tensor r.g) 0 id (path r t) 1 Set.univ t := by
  refine ⟨?_, (hasDerivAt_id t).hasDerivWithinAt, ?_⟩
  · rw [path_init]
    exact ⟨h.temporalAt (by enat_omega), contDiffAt_const,
      (Ray.radicand_zero_pos h.temporal).mpr (fun e => h.valid.ray_neg.ne (congrFun e 0))⟩
  apply HasDerivAt.hasDerivWithinAt
  rw [path_init, one_smul]
  let v := Ray.rhs (tensor r.g) 0 t (r.pose t).ray
  let z := fun u => (r.pose u).ray
  have d : HasDerivAt z (v + (0, r.v.κ • (z t).2)) t :=
    ray_sol h.valid (h.temporalAt (by enat_omega)) h.motion.self_of_nhds
  have dx : HasDerivAt (fun u => (z u).1) (v.1+0) t := d.fst
  have dp : HasDerivAt (fun u => (z u).2) (v.2+r.v.κ • (z t).2) t := d.snd
  simpa [boost_one] using! dx.prodMk ((boost_der (r := r)).smul dp)

omit h in
private lemma mv_vel :
    Raw.mv U (r.cov t) = Ray.velocity (tensor r.g) 0 t (r.pose t).ray := by
  change Mat.mv (unpack U) _ = _
  rw [invTen_unpack]
  rfl

private lemma tick :
    Ray.tick (tensor r.g) 0 t (path r t t) = σ := by
  rw [path_init, mv_vel]
  exact Ray.clock_eq h.temporal _ _

omit h in
private lemma mom :
    (fun u => Ray.momentum (tensor r.g) 0 u (path r t u)) =
      (fun u => boost r t u • r.cov u) := by
  funext u
  simpa only [mul_zero] using!
    Ray.cov_dil (g := unpack (r.metric u)) (μ := 0)
      (show 0 ≤ boost r t u from (Real.exp_pos _).le) (r.pose u).ray.2

private lemma boosted : HamAt Set.univ t r.metric (fun u => boost r t u • r.cov u) P σ 0 := by
  have d := h.along.er
  dsimp only [id_eq] at d
  rw [h.tick, one_mul, mom] at d
  simpa only [tensor, Function.comp_def, pack_unpack] using! d

-- end internal

theorem deriv_event :
    HasDerivAt r.event (σ • Raw.mv U (r.cov t)) t := /-impl-/ by
  rw [← h.tick, mv_vel]
  simpa only [hasDerivWithinAt_univ, one_mul, id_eq, path_init] using! h.along.base

theorem ham : HamAt Set.univ t r.metric r.cov P σ r.v.κ := /-impl-/ by
  obtain ⟨det, ne, null, dm, dp⟩ := h.boosted
  simp only [boost_one, one_smul, zero_smul, add_zero] at ne null dm dp
  refine ⟨det, ne, null, dm, ?_⟩
  have dv := h.cov_reg.diff1.hasDerivAt
  have e := ((boost_der (r := r)).smul dv).unique (hasDerivWithinAt_univ.mp dp)
  rw [boost_one, one_smul, neg_smul, ← sub_eq_add_neg] at e
  rw [← e, sub_add_cancel]
  exact dv.hasDerivWithinAt

theorem spin :
    Raw.spin (r.metric t) U P (σ • r.cov t) (r.screen t) (deriv r.screen t) = r.v.ω := /-impl-/ by
  let b := fun u => screenPair (unpack (r.metric u)) (r.pose u).ray.2
  have screen (u : ℝ) (hu : r.Runs u) : Raw.Screen (r.metric u) (r.cov u) (b u) := by
    simpa only [pack_unpack] using!
      screenPair_screen hu.temporal hu.valid.ray_neg.ne _
  have hp : (path r t t).2 0 ≠ 0 := by rw [path_init]; exact h.valid.ray_neg.ne
  have d := h.along.spin hp
  dsimp only [id_eq] at d
  rw [h.tick] at d
  simp only [tensor, Function.comp_def, pack_unpack, one_mul] at d
  have be : (fun u => screenPair (unpack (r.metric u)) (path r t u).2) = b := by
    funext u
    dsimp only [b, screenPair, path]
    have n : boost r t u ≠ 0 := (Real.exp_pos _).ne'
    rw [screenY_smul _ n, screenZ_smul _ n]
  obtain ⟨de, dc, hs⟩ := d
  change HasDerivWithinAt (fun u => screenPair (unpack (r.metric u)) (path r t u).2) _ _ _ at dc
  rw [be] at dc
  rw [path_init] at hs
  let a0 := Cyl.spin (tensor r.g) t (r.pose t).ray
  have da : HasDerivAt (fun u => (r.frame u).2) (a0 - r.v.ω) t := h.motion.self_of_nhds.snd
  have e := h.ham.spin_rot dc da.hasDerivWithinAt h.screen_reg.diff1.hasDerivAt.hasDerivWithinAt
    ((h.eventually.mono screen).filter_mono nhdsWithin_le_nhds)
    (Set.mem_univ _) (uniqueDiffWithinAt_univ)
  change a0 = Raw.spin (r.metric t) U P (σ • r.cov t) (b t) de at hs
  rw [← hs, sub_sub_cancel] at e
  exact e

/-! ## The ray in aligned coordinates -/

-- begin internal

local notation "ζ" => (X.cons 0 (X.cons (-1) 0) : X 4)
local notation "peak" => (lift pole)
local notation "basePt" => (Ray.event t peak)
local notation "G" => tensor r.g
local notation "G'" => pullMetric r.phi G

private lemma chart2 : Ray.ChartAt 2 r.phi basePt :=
  Kernel.chart_at h.frame_reg.fst h.valid focus

omit h in
private lemma phi_event : r.phi basePt = r.event t := by
  unfold phi Source.chart Ray.event
  rw [X.cons_zero, X.tail_cons]
  rfl

omit h in
private lemma cot : Ray.cot r.phi t peak = (r.pose t).ray := by
  have : Ray.slice r.phi t = (r.pose t).fwd := by
    funext x
    simp [Ray.slice, phi, Source.chart]
  rw [Ray.cot, this]
  rfl

private lemma here : TemporalAt 2 G (r.phi basePt) := phi_event.symm ▸ h.temporalAt (by enat_omega)

private lemma there : TemporalAt 2 G' basePt := h.chart2.temporalAt h.here

omit h in
private lemma ne : peak.2 ≠ 0 := by
  intro e
  simpa [lift] using congrFun e 0

private lemma good : Ray.Good G' 0 t peak :=
  ⟨h.there, contDiffAt_const, (Ray.radicand_zero_pos h.there.temporal).mpr ne⟩

private lemma skew : Wedge.skew c r.v (G' ∘ X.cons t) = 0 :=
  Wedge.skew_of_frame (h.frame_reg.lower (by enat_omega)) h.valid
    (h.temporalAt (by enat_omega)) h.motion.self_of_nhds

private lemma speed : Ray.speed (G' basePt) 0 peak.2 = 0 := by
  have e := (show CAt 1 (X.cons t) focus by est).thenPost
    (h.there.smooth.lower (by enat_omega))
  have z := Wedge.axialV_zero (g := G' ∘ X.cons t) e h.there.temporal h.skew
  exact (Wedge.axialV_speed h.there.temporal).symm.trans z

private lemma phase : Ray.momentum G' 0 t peak = ζ := by
  have z : Ray.ham (G' basePt) 0 peak.2 = 0 := by
    simpa [h.speed] using (Ray.dot_speed h.there.temporal h.good.rad).symm
  change X.cons (-Ray.ham _ 0 _) _ = _
  rw [z, neg_zero]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [lift, pole]

-- end internal

/-- The transported momentum is `−dv` in aligned coordinates. -/
theorem cov_phi :
    (jac r.phi (X.cons t focus)).tp.mv (r.cov t) = X.cons 0 (X.cons (-1) 0) := /-impl-/ by
  have p := h.chart2.momentum_pull h.here.temporal 0
  rw [cot] at p
  exact p.symm.trans h.phase

/-! ## Indicial operator and flux -/

-- begin internal

open Wave

local notation "ρ" => ((r.v.κ + ∑ i, r.v.b i) / 2)

private def jacTerm (r : Conductor c) (t : ℝ) : ℝ :=
  fderiv ℝ (fun x => Real.log (jac r.phi x).det) (X.cons t focus) (X.cons 1 0)

private lemma vol_der :
    HasDerivAt (fun u => Real.log (jac r.phi (X.cons u focus)).det) (jacTerm r t) t := by
  have d := ((jac_reg h.chart2.reg).det.diff (by enat_omega)).log h.chart2.det
  exact (((Run.here (hasDerivAt_id' t)).cons (Run.const focus)).map d).der

section
variable {ι : Type} [DecidableEq ι] {L : LinearEq ι}

omit h in
private lemma bmat_metric {g : GField} {z : Ray.Phase 3}
    (ht : Temporal (g (Ray.event t z))) (hp : L.prin (Ray.event t z) = wpOf (g (Ray.event t z))) :
    bmat L true t z = Wave.gen L (Ray.event t z) (Ray.momentum g 0 t z) := by
  change Wave.gen _ _ (Wave.cov (L.prin _) _ _) = _
  rw [hp, Wave.cov, ht.root_wpOf]
  rfl

local notation "A" => L.align r.phi

/-- Chart covariance of bmat + indicial specialization. -/
private lemma ind_law (hp : L.prin = wpOf ∘ G) :
    Matrix.of (indicial r.v (A basePt)) =
    Wave.gen L (r.event t) (r.cov t) - (ρ + jacTerm r t / 2) • (1 : Matrix ι ι ℝ) := by
  have ch := h.chart2.of_le (j := 1) (by enat_omega)
  have ht := h.here.temporal

  have et : (A).prin =ᶠ[𝓝 basePt] wpOf ∘ G' := by
    filter_upwards [ch.eventually (by simp),
      ch.reg.continuousAt.eventually h.here.eventually_temporal] with x cx hx
    exact Kernel.wp_align cx hx (congrFun hp _)
  have axial : Wave.gen A basePt ζ =
      Matrix.of (indicial r.v (A basePt)) + ρ • (1 : Matrix ι ι ℝ) :=
    Wedge.gen_axis (h.there.of_le (by enat_omega)) et
      (le_trans (by decide) h.usable.good.many) (h.eventually.mono fun _ hu => hu.skew)
  have speed0 : (Ray.hamil (Wave.ham (A).prin true t) peak).1 = 0 := by
    have e : ContinuousAt (Ray.event t) peak := (Ray.event_reg t peak).right.continuousAt
    have ham : Wave.ham (A).prin true t =ᶠ[𝓝 peak] Ray.H G' 0 t := by
      filter_upwards [e.eventually et, e.eventually h.there.eventually_temporal] with z ez hz
      rw [Wave.ham, ez]
      exact hz.root_wpOf _
    have : Ray.hamil (Wave.ham (A).prin true t) peak = Ray.rhs G' 0 t peak := by
      unfold Ray.rhs Ray.hamil pd
      rw [ham.fderiv_eq]
    rw [this, h.good.rhs_fst]
    exact h.speed

  have pg : (L.prin (r.phi basePt)).Good := hp.symm ▸ ht.wpOf_good
  have d : DifferentiableAt ℝ L.prin (r.phi basePt) := hp.symm ▸
    (h.here.smooth.thenPost (ht.cAt_wpOf.lower le_top)).diff (by enat_omega)
  have covar := LinearEq.align_bmat ch pg d true ne

  have htg : Temporal (G (Ray.event t (r.pose t).ray)) := h.temporal
  rw [cot, bmat_metric h.there.temporal et.self_of_nhds, h.phase, axial,
    bmat_metric htg (congrFun hp _), speed0] at covar
  rw [← add_sub_cancel_right (Matrix.of _) (ρ • (1 : Matrix ι ι ℝ)), covar,
    sub_sub, ← add_smul, add_comm _ ρ]
  rfl

end

private lemma log_flux (b : ℝ) (hb : 0 < b) :
    Real.log (fluxFactor (r.metric t) (b • r.cov t)) =
    Real.log b + 2 * Real.log (r.density t) - Real.log (jac r.phi basePt).det := by
  let d := (jac (r.pose t).fwd focus).det
  have hz : CAt 1 r.pose (basePt 0) := by
    rw [Ray.event, X.cons_zero]
    exact (h.frame_reg.lower (by enat_omega)).fst
  have v : (r.pose (basePt 0)).Valid := by rw [Ray.event, X.cons_zero]; exact h.valid
  have e : (jac r.phi basePt).det = d := by
    rw [phi, chart_det_eq hz v, Ray.event, X.cons_zero, X.tail_cons]
    rfl
  have nd : d ≠ 0 := e ▸ h.chart2.det
  let f := fluxFactor (r.metric t) (r.cov t)
  have pf : 0 < f := fluxFactor_pos h.temporal h.ham.ne h.ham.null
  have den : r.density t ^ 2 = f * |d| := by
    have hpos := Real.sq_sqrt (mul_nonneg pf.le (abs_nonneg d))
    unfold f fluxFactor at hpos ⊢
    have p : 0 < Raw.mv U (r.cov t) 0 := Frame.speed_pos h.valid h.temporal
    rw [abs_of_pos p] at hpos ⊢
    exact hpos
  have scale : fluxFactor (r.metric t) (b • r.cov t) = b * f := by
    unfold f fluxFactor
    have mv : Raw.mv U (b • r.cov t) = b • Raw.mv U (r.cov t) := Mat.mv_smul ..
    rw [mv, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hb, mul_left_comm]
  have sq : 2 * Real.log (r.density t) = Real.log (r.density t ^ 2) := by
    rw [Real.log_pow]; norm_num
  rw [scale, Real.log_mul hb.ne' pf.ne', e, sq, den,
    Real.log_mul pf.ne' (abs_ne_zero.mpr nd), Real.log_abs, ← add_assoc, add_sub_cancel_right]

/-- Differentiate log flux along the boosted (ordinary Hamilton) trajectory. -/
private lemma gain :
    r.f.gainRate r.g (r.event t) (r.cov t) =
    r.shift t - deriv r.density t / r.density t + (ρ + jacTerm r t / 2) := by
  let b := boost r t
  have bp (u) : 0 < b u := Real.exp_pos _
  have b1 : b t = 1 := boost_one
  let v := σ • (Raw.mv U (r.cov t), Raw.freqDrift U P (r.cov t))
  have vx : HasDerivAt r.event v.1 t := h.deriv_event
  have vp : Run t (fun u => b u • r.cov u) (r.cov t) v.2 := by
    refine ⟨by rw [b1, one_smul], ?_⟩
    simpa only [boost_one, one_smul, zero_smul, add_zero] using!
      hasDerivWithinAt_univ.mp h.boosted.freq

  let F := fun z : Ray.Phase 4 => Real.log (fluxFactor (r.g z.1) z.2)
  let y := (r.event t, r.cov t)
  have hy : CAt 1 (fun z => (r.g z.1, z.2)) y := by
    have : CAt 1 r.g y.1 := h.greg
    est
  have df : DifferentiableAt ℝ F y :=
    (hy.thenPost ((fluxFactor_smooth h.temporal h.ham.ne h.ham.null).lower le_top)).diff1.log
      (fluxFactor_pos h.temporal h.ham.ne h.ham.null).ne'
  have dir : fderiv ℝ F y v =
      -r.v.κ / b t + 2 * (deriv r.density t / r.density t) - jacTerm r t := by
    apply (((Run.here vx).pair vp).map df).der.unique
    have dd := (h.density_reg.diff1.hasDerivAt.log h.density_pos.ne').const_mul 2
    exact (((boost_der.log (bp t).ne').add dd).sub h.vol_der).congr_of_eventuallyEq
      (h.eventually.mono fun u hu => hu.log_flux _ (bp u))
  change -(Raw.z a ⬝ᵥ v.1) - fderiv ℝ F y v / 2 = _
  rw [dir, b1, shift, mu, vx.deriv, m, Fin.sum_univ_two,
    h.usable.good.b_eq 0, h.usable.good.b_eq 1, mul_sub, h.usable.good.κs]
  ring

section
variable {ι : Type} [DecidableEq ι] [Fintype ι] {L : LinearEq ι}
  (hp : L.prin = wpOf ∘ tensor r.g)
include hp

/-- Cancel chart and transport gains: the shift plus the frame density absorbs both. -/
private lemma flux {v b : ι → ℝ}
    (gen : (Wave.gen L (r.event t) (r.cov t)).mulVec v =
      σ • b + r.f.gainRate r.g (r.event t) (r.cov t) • v) :
    (indicialL r.v (L.align r.phi basePt) - r.shift t • ContinuousLinearMap.id ℝ (ι → ℝ)) v =
      σ • b - (deriv r.density t / r.density t) • v := by
  change (Matrix.of (indicial r.v (L.align r.phi basePt))).mulVec v - r.shift t • v = _
  rw [h.ind_law hp, Matrix.sub_mulVec, gen, Matrix.smul_mulVec, Matrix.one_mulVec,
    h.gain, add_smul, sub_smul]
  abel

private lemma axial (hr : CAt 0 L (r.event t)) :
    CAt 0 (fun u => indicialL r.v (L.align r.phi (X.cons u focus))) t := by
  have hL : CAt 0 (L.align r.phi) basePt :=
    LinearEq.cAt_align (h.chart2.reg.lower (by enat_omega)) h.chart2.det (by rwa [phi_event])
  have d : 0 < crossCoeff (L.align r.phi basePt) :=
    Kernel.cross_pos (v := r.v) (g := tensor r.g) (h.frame_reg.lower (by enat_omega)).fst h.valid
      h.motion.self_of_nhds.fst (h.temporalAt (by enat_omega)) (congrFun hp _)
  have reg : CAt 0 (indicial r.v) (L.align r.phi basePt) := by
    unfold indicial Coeff.low crossCoeff Coeff.p WP.d
    est
    exact d.ne'
  let mat : (ι → ι → ℝ) →ₗ[ℝ] ((ι → ℝ) →L[ℝ] ι → ℝ) :=
    (Matrix.ofLinearEquiv ℝ ≪≫ₗ Matrix.toLin' ≪≫ₗ LinearMap.toContinuousLinearMap).toLinearMap
  exact (((show CAt 0 (fun u => X.cons u focus) t from by est).thenPost hL).thenPost reg).clm
    mat.toContinuousLinearMap

end

private lemma shifted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E →L[ℝ] E} (hf : CAt 0 f t) :
    CAt 0 (fun u => f u - r.shift u • ContinuousLinearMap.id ℝ E) t :=
  hf.sub (h.cont_shift.smul contDiffAt_const)

-- end internal

/-! ## Specialization to the E, C and X waves -/

theorem cont_axialE : CAt 0 r.axialE t := /-impl-/
  h.axial rfl (Frozen.eWave_cAt h.greg₂ h.temporal
    (h.usable.data.lower (by enat_omega)))

theorem cont_shiftedE : CAt 0 r.shiftedE t := /-impl-/ h.shifted h.cont_axialE

theorem fluxE (v : Ten ℝ) :
    r.shiftedE t v =
      σ • Raw.eDrift (r.metric t) U P a (r.cov t) v -
      (deriv r.density t / r.density t) • v := /-impl-/ by
  exact h.flux rfl (r.f.gen_eWave h.greg h.temporal h.ham.ne h.ham.null _)

theorem cont_axialC : CAt 0 r.axialC t := /-impl-/
  h.axial rfl (Frozen.cWave_cAt h.greg h.temporal h.aux)

theorem cont_shiftedC : CAt 0 r.shiftedC t := /-impl-/ h.shifted h.cont_axialC

theorem fluxC (v : X 4) :
    r.shiftedC t v =
      σ • Raw.cDrift (r.metric t) U a C (r.cov t) v -
      (deriv r.density t / r.density t) • v := /-impl-/ by
  exact h.flux rfl (r.f.gen_cWave h.greg h.temporal h.ham.ne h.ham.null _)

theorem cont_axialX : CAt 0 r.axialX t := /-impl-/
  h.axial rfl (Frozen.xWave_cAt h.greg₂ h.temporal h.aux)

theorem cont_shiftedX : CAt 0 r.shiftedX t := /-impl-/ h.shifted h.cont_axialX

theorem fluxX (v : X 4) :
    r.shiftedX t v =
      σ • Raw.xDrift U a C (r.cov t) v -
      (deriv r.density t / r.density t) • v := /-impl-/ by
  exact h.flux rfl (r.f.gen_xWave h.greg h.temporal h.ham.ne h.ham.null _)

/-! ## Consequences on indicial solutions

We allow any scalar shift, e.g. `μ=r.shift t` for dynamics by the
unshifted indicial operators. -/

variable {μ : ℝ} {y : ℝ → Ten ℝ}

-- begin internal

omit h in
private lemma combine {E : Type} [AddCommGroup E] [Module ℝ E]
    (x y : E) (b d : ℝ) : x - d • y + b • y = x + (b - d) • y := by
  rw [sub_smul]; abel

-- end internal

theorem gauge_deriv {v : ℝ → X 4}
    (dv : HasDerivAt v (r.shiftedX t (v t) + μ • v t) t) :
    HasDerivAt (fun u => r.gauge u (v u))
      (r.shiftedE t (r.gauge t (v t)) + (μ + r.v.κ) • r.gauge t (v t)) t := /-impl-/ by
  rw [h.fluxX, combine] at dv
  rw [h.fluxE, combine, add_sub_right_comm]
  exact hasDerivWithinAt_univ.mp (h.ham.symJ_deriv dv.hasDerivWithinAt)

theorem lorenz_deriv (dy : HasDerivAt y (r.shiftedE t (y t) + μ • y t) t) :
    HasDerivAt (fun u => r.lorenz u (y u))
      (r.shiftedC t (r.lorenz t (y t)) + (μ + r.v.κ) • r.lorenz t (y t)) t := /-impl-/ by
  rw [h.fluxE, combine] at dy
  rw [h.fluxC, combine, add_sub_right_comm]
  exact hasDerivWithinAt_univ.mp (h.ham.symC_deriv dy.hasDerivWithinAt)

theorem project_deriv (dy : HasDerivAt y (r.shiftedE t (y t) + μ • y t) t)
    (hy : r.lorenz t (y t) = 0) :
    HasDerivAt (fun u => r.project u (y u))
      (Raw.ttDrift r.v.ω (r.project t (y t)) + μ • r.project t (y t)) t := /-impl-/ by
  rw [h.fluxE, combine] at dy
  have d := hasDerivWithinAt_univ.mp (h.ham.readTT_deriv dy.hasDerivWithinAt hy
    h.screen_reg.diff1.hasDerivAt.hasDerivWithinAt
    ((h.eventually.mono fun _ hu => Frame.screen_cov hu.valid hu.temporal).filter_mono
      nhdsWithin_le_nhds)
    (Set.mem_univ _))
  rw [h.spin] at d
  let w := Raw.readTT (r.screen t) (y t)
  change HasDerivAt _ (Raw.ttDrift r.v.ω (r.density t • w) + μ • r.density t • w) t
  have e : Raw.ttDrift r.v.ω (r.density t • w) = r.density t • Raw.ttDrift r.v.ω w := by
    funext i
    fin_cases i <;> simp [Raw.ttDrift] <;> ring
  have ds := h.density_reg.diff1.hasDerivAt.smul d
  rw [smul_add, smul_smul, mul_sub, mul_div_cancel₀ _ h.density_pos.ne', sub_smul,
    add_assoc, sub_add_cancel] at ds
  rw [e, smul_smul, mul_comm]
  exact ds

end Runs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor
