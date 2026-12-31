module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Gauge
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Scan
public import OAI.Analysis.AsymptoticField.Flow.Quantitative
public import OAI.Analysis.AsymptoticField.Flow.Regularity
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.Stress.Bounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.LocalNewtonPotentials


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.PlanarIsometry OAI.Analysis.AsymptoticField.SpatialIntegral
open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Set Metric Filter
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise

/-!
## Physical equations

Identification of the Eulerian solution on each played shot. We verify
the equations by pulling back through the moving parcel chart. For the
material one-form derivative, use the badge relations at nonzero
weight: the unit direction from the guarded evaluation agrees nearby.
No regularity of the physical *unit direction* across vanishing weights
is needed here.
-/

section

variable [Scale]

open Material Asymptotic.Wind

namespace Still.Fine

lemma b [NearlyInternal.ColKernelTheory] {F : Still} {e} (h : F.Fine e) :
    F.raw.b = Chart.velocity F.Y F.c.w.N :=
  NearlyInternal.cBs_ccurl h.regular_m
    (BoundedSupport.iff_isBounded.mpr (h.chart.bounded_impulse h.state))

lemma b_bound [NearlyInternal.ColKernelTheory] {F : Still} {e} (h : F.Fine e)
    (r : Regular F.raw.ω) {K} (hk : ∀ y, ‖F.raw.ω y‖ ≤ K) (x) : ‖F.raw.b x‖ ≤ K :=
  NearlyInternal.cBs_le_unit r (Raw.Proof.wsupport h.confinement) hk x

end Still.Fine

namespace Shot.Ready

variable [NearlyInternal.ColKernelTheory]
variable {s : Shot} {W T : ℝ} {τ t : 𝓡} {p : AsymptoticVector3} (h : s.Ready W T τ)
include h

lemma confined : Raw.Confined (s.showtime T) s.raw :=
  fun _ ht => (h.fine ht).confinement

lemma motion_reg (b) : RegularOn (fun q => s.motion q.1 b q.2) (s.showtime T ×ˢ univ) :=
  h.scan.reg_Y b

lemma n_reg (b) : RegularOn (fun q => s.n q.1 b q.2) (s.showtime T ×ˢ univ) :=
  h.scan.reg_n b

-- Material estimates; no bandwidth cost in time.
lemma motion_jet (ht : t ∈ s.showtime T) (b p) :
    JetBound (closedBall 0 T ×ˢ closedBall 0 s.e.R⁻¹)
      (fun q => s.motion q.1 b q.2) (t, p) 1 :=
  (h.scan.Y b).jet h.scan.region ht p

lemma n_jet (ht : t ∈ s.showtime T) (b p) :
    JetBound (closedBall 0 T ×ˢ closedBall 0 s.e.R⁻¹)
      (fun q => s.n q.1 b q.2) (t, p) s.e.R :=
  (h.scan.n b).jet h.scan.region ht p

lemma window (ht : t ∈ s.showtime T) : (s.raw t).Window s.e.price := h.scan.window ht

lemma reg : RegularOn (Function.uncurry s.raw) (s.showtime T ×ˢ univ) := h.scan.reg

lemma regAt (ht : t ∈ s.showtime T) (x) : RegularAt (Function.uncurry s.raw) (t, x) :=
  h.reg.regAt (prod_mem_nhds (isOpen_thicken.mem_nhds ht) univ_mem)

lemma motion_regularAt (ht : t ∈ s.showtime T) (b p) :
    RegularAt (Function.uncurry (fun t => s.motion t b)) (t, p) :=
  (h.motion_reg b).regAt (prod_mem_nhds (isOpen_thicken.mem_nhds ht) univ_mem)

private lemma tangent (ht : t ∈ s.showtime T) (b) (hp : p ∈ tube (4 / 5))
    (ha : s.r.badge.a b p ≠ 0) :
    Chart.tangent (s.motion t) s.r.F.W b p =
    Raw.dir ((s.raw t).W (s.motion t b p)) := by
  obtain ⟨_, k, hk, e, _⟩ := h.cassette.badge.agrees b p ha
  have eq : (s.raw t).W (s.motion t b p) =
      jacobianWithin univ (s.motion t b) p *ᵥ s.r.badge.W b p :=
    (h.fine ht).W b hp
  rw [eq, e, Matrix.mulVec_smul, Raw.dir_smul hk]
  rfl

lemma n_dot (ht : t ∈ s.showtime T) (b) (hp : p ∈ tube (5 / 8)) :
    dirDerivWithin univ 1 (fun t => s.n t b p) t =
      (s.u * τ) • ((jacobianWithin univ (s.motion t b) p)ᵀ *ᵥ (s.raw t).force (s.motion t b p)) := by
  obtain ⟨i, g⟩ := exists_now ht
  have hp' : p ∈ tube (4 / 5) := tube_mono (by norm_num) hp
  have ae : (s.raw t).a (s.motion t b p) = s.r.badge.a b p :=
    (h.fine ht).a b hp'
  rw [dirDerivWithin_of_hasDerivAt (h.deriv_n g b p), Raw.force, ae]
  have hb := h.cassette.badge
  by_cases hz : s.r.badge.a b p = 0
  · rw [hb.off b p hz, hz, zero_smul, smul_zero, zero_pow (by decide),
        zero_smul, Matrix.mulVec_zero, smul_zero]
  obtain ⟨_, k, _, w, a⟩ := hb.agrees b p hz
  have ha := ((hb.ba b).reg.regAt univ_mem).diff.continuousAt.eventually_ne hz
  have hd := (h.window ht).safe _ (mt (ae.symm.trans ·) hz)
  have hr : RegularAt (fun y => Raw.dir ((s.raw t).W y)) (s.motion t b p) := by
    have ne := norm_pos_iff.mp ((inv_pos.mpr s.e.price_pos).trans_le hd)
    exact (Raw.reg_dir ne).comp ((h.window ht).reg.snd.fst.regAt univ_mem)
  have eW : (s.raw t).W (s.motion t b p) =
      jacobianWithin univ (s.motion t b) p *ᵥ s.r.badge.W b p := (h.fine ht).W b hp'
  have chain :
      dirDerivWithin univ ((s.raw t).W (s.motion t b p))
        (fun y => Raw.dir ((s.raw t).W y)) (s.motion t b p) =
      dirDerivWithin univ (s.r.badge.W b p) (Chart.tangent (s.motion t) s.r.F.W b) p := by
    rw [eW, jacobianWithin_mulVec, ← hr.cdr.dirDerivWithin_after
      (f := s.motion t b) (slice (h.motion_regularAt ht b p)).cdr]
    refine cds_congr_nhds ?_ [_]
    filter_upwards [tube_nhds (s := 4 / 5) (by norm_num) hp, ha] with q hq hne
    exact (h.tangent ht b hq hne).symm
  rw [chain, w, dirDerivWithin_smul_dir, a, Matrix.mulVec_smul, Matrix.mulVec_smul,
      (h.story g).stress h.cassette.force b hp' (ha.mono fun q hne => (hb.agrees b q hne).1),
      mul_smul, mul_smul, mul_smul]
  rfl

lemma b_eq (ht : t ∈ s.showtime T) :
    (s.raw t).b = Chart.velocity (s.motion t) (s.n t) :=
  (h.fine ht).b

private lemma motion_deriv (ht : t ∈ s.showtime T) (b) (hp : p ∈ tube (5 / 8)) :
    HasDerivAt (fun t => s.motion t b p) (s.vel t (s.motion t b p)) t := by
  obtain ⟨i, g⟩ := exists_now ht
  let X (t) := (s.atTime t).w.X b p
  let d := (s.p.step i t).drive (s.atTime t).w b p
  let y := fun t => s.p.chart t b
  have dy : RegularAt (Function.uncurry y) (t, X t) := (h.chart_regular b).regAt univ_mem
  have dx : HasDerivAt X (s.u • d) t := (h.deriv_x g b hp).const_add p
  apply (hasDerivAt_dirDerivWithin_comp dy.diff ((hasDerivAt_id' t).prodMk dx)).congr_deriv
  have dot : dirDerivWithin univ 1 (fun z => y z (X t)) t = s.p.play.prog t (s.motion t b p) := by
    exact dirDerivWithin_of_hasDerivAt ((h.play.atAll t).ode
      (((h.playback.base b).bound (X t)).trans h.playback.work.le))
  have dot2 : (s.raw t).b (s.motion t b p) = jacobianWithin univ (y t) (X t) *ᵥ d := by
    rw [h.b_eq ht]
    exact (h.story g).vel _ _ (tube_mono (by norm_num) hp)
  rw [dy.dirDerivWithin_pair, vel, Raw.vel, dot2,
    jacobianWithin_mulVec, dirDerivWithin_smul_dir, ← dot]
  rfl

lemma trajectory (b) (hp : p ∈ tube (5 / 8)) :
    CTraj s.vel (fun t => s.motion t b p) (s.showtime T) where
  ni := (h.scan.Y b).ni.comp (NearlyInternalOn.id.prod (.const p)) fun _ ht => ⟨ht, trivial⟩
  deriv _ ht := (h.motion_deriv ht b hp).hasDerivWithinAt

variable [HarmCol]

lemma reg_vel : RegularOn (Function.uncurry s.vel) (s.showtime T ×ˢ univ) :=
  Raw.velocity_regularOn isOpen_thicken h.reg (fun _ ht => (h.window ht).support)
    (h.play.regular_prog.mono (subset_univ _)) (RegularOn.const _)

private lemma moving (ht : t ∈ s.showtime T) (b) (hp : p ∈ tube (1 / 2)) :
    Change t 0 (s.vel t) (fun t => s.motion t b) p where
  base := .const _
  space := (h.reg_vel.holdLeft ht).regAt univ_mem
  chart := h.motion_regularAt ht b p
  drives := by
    filter_upwards [tube_nhds (s := 5 / 8) (by norm_num) hp] with y hy
    rw [rate_eq (h.motion_regularAt ht b y), Pi.zero_apply, dirDerivWithin_zero_dir, add_zero]
    exact dirDerivWithin_of_hasDerivAt (h.motion_deriv ht b hy)

lemma picture :
    Raw.Picture (s.showtime T) s.p.play.prog (fun _ => s.u) (fun _ => τ) s.e.price s.raw where
  reg := h.reg
  window _ := h.window
  eqn t ht := Raw.shader_of_local (h.regAt ht) fun x => by
    by_cases hx : x ∈ Chart.image (s.motion t) (1 / 2)
    swap
    · exact Raw.Local.off (h.scan.off ht hx)
    obtain ⟨b, p, hp, rfl⟩ := Chart.mem_image_iff.mp hx
    -- In label coordinates the vorticity is the curl of the label one-form;
    -- both tangent and scalar are constant in time.
    have rz := ((h.cassette.badge.bW b).reg.regAt (x := p) univ_mem).liftRight (x := t)
    refine Raw.Local.push (P := fun t => s.motion t b)
      (h.moving ht b hp) (h.window ht) (h.regAt ht _)
      ((h.fine ht).sign b (tube_mono (by norm_num) hp)).ne'
      (w := fun z => ccurl univ (s.n z b))
      (F := fun p => dirDerivWithin univ 1 (fun t => s.n t b p) t)
      (Z := fun _ => s.r.badge.W b) (m := fun _ => s.r.badge.a b) ?_ ?_ ?_ rz ?_ ?_
    · simp only [vort, Pi.zero_apply, map_zero, LinearMap.zero_apply, zero_add]
      exact (((h.scan.reg_n b).regAt
        (prod_mem_nhds (isOpen_thicken.mem_nhds ht) univ_mem)).cdat_ccurl 1).eqn
    · rw [moves, rate_eq (f := fun _ => s.r.badge.W b) rz,
        Pi.zero_apply, dirDerivWithin_zero_dir, add_zero]
      exact (dirDerivWithin_const ..).trans (dirDerivWithin_const ..).symm
    · have r := ((h.cassette.badge.ba b).reg.regAt (x := p) univ_mem).liftRight (x := t)
      rw [rate_eq (f := fun _ => s.r.badge.a b) r, Pi.zero_apply, dirDerivWithin_zero_dir, add_zero]
      exact dirDerivWithin_const ..
    · filter_upwards [prod_mem_nhds (isOpen_thicken.mem_nhds ht)
        (tube_nhds (s := 4 / 5) (by norm_num) hp)] with q hq
      have f := h.fine hq.1
      exact ⟨f.pull _ hq.2, f.W _ hq.2, f.a _ hq.2⟩
    · filter_upwards [tube_nhds (s := 5 / 8) (by norm_num) hp] with y hy
      rw [Matrix.mulVec_smul, h.n_dot ht b hy]

/-! ### Estimates from instantaneous vorticity -/

omit [HarmCol] in
lemma sized (ht : t ∈ s.showtime T) : Chart.Sized s.e (s.motion t) := by
  obtain ⟨_, g⟩ := exists_now ht
  exact (h.story g).toSized

omit [HarmCol] in
lemma strength (ht : t ∈ s.showtime T)
    {K : ℝ} (hk : ∀ b p, ‖ccurl univ (s.n t b) p‖ ≤ K) (x) :
    ‖(s.raw t).ω x‖ ≤ s.e.L ^ 2 * K :=
  (h.sized ht).curl_bound (h.fine ht).state hk x

lemma tiny (ht : t ∈ s.showtime T) (x) : s.p.play.Tiny s.vel t x (s.e.L⁻¹ ^ 5) := by
  obtain ⟨big, g⟩ : ∃ big, s.tape.Run s.e big s.r.F s.r.w s.u := ⟨_, h.run⟩
  have w := h.good g ht
  obtain ⟨K, hk, hv⟩ : ∃ K, (∀ b p, ‖ccurl univ (s.n t b) p‖ ≤ K) ∧
      s.e.radius big * (s.e.L ^ 2 * K) ≤ s.e.L⁻¹ ^ 5 := by
    cases big
    · refine ⟨_, fun b => (w.ok.bN b).ccurl.bound, ?_⟩
      simp only [EvalParams.radius, Bool.false_eq_true, ↓reduceIte]
      eval_bound s.e
    · refine ⟨_, w.curl rfl, ?_⟩
      simp only [EvalParams.radius, ↓reduceIte]
      eval_bound s.e
  have vort := h.strength ht hk
  exact Play.Tiny.of_vort (μ := s.u) rfl (h.window ht).reg.fst
    (Raw.Proof.wsupport (h.fine ht).confinement) vort
    ((mul_le_mul_of_nonneg_right g.clock ((norm_nonneg _).trans (vort x))).trans hv)

lemma vel_lip (ht : t ∈ s.showtime T) {x y} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖s.vel t x - s.vel t y‖ ≤ T⁻¹ * ‖x - y‖ := by
  have jac {z} (hz : ‖z‖ ≤ 1) : ‖jacobianWithin univ (s.vel t) z‖ ≤ T⁻¹ := by
    exact um_pass ((h.tiny ht z).jac.trans (le_trans (by eval_bound s.e)
        (one_le_inv₀ h.pos |>.mpr h.width)))
      ((VJet.norm_jacobianWithin_ceval_unit (s.p.play.cmd t) hz).trans (h.play.jet_cmd t).norm)
  refine (h.reg_vel.holdLeft ht).step_to_univ fun _ hr => ?_
  rw [← jacobianWithin_mulVec]
  exact (norm_mulVec_le ..).trans
    (mul_le_mul_of_nonneg_right (jac (seg_box hy hx hr)) (norm_nonneg _))

lemma room : Room s.vel s.p.play.prog (s.showtime T) W 1 (s.e.L ^ 2) := by
  refine h.play.room
    (by simpa using inv_anti₀ s.e.Linv_pos h.playback.rate)
    (inv_inv _).le (pow_nonneg s.e.Linv_pos.le 5) ?_ ?_
    h.reg_vel (fun t ht x _ => h.tiny ht x)
  · exact lt_of_le_of_lt (by eval_bound s.e) s.e.Linv_lt
  · exact short_thicken h.width h.playback.short

end Shot.Ready

lemma tight_of_room
    {v H : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {I} {W M}
    (o : IsOpen I) (c : I.OrdConnected) (w : 1 < W) (m : 0 ≤ M)
    (r : Room v H I W 1 M)
    (g : RegularOn (Function.uncurry v) (I ×ˢ univ))
    (d : ∀ t ∈ I, ∀ x, cdiv univ (v t) x = 0) :
    Raw.Tight I v M := by
  intro a ha
  let F := cflow v a
  have reg := RegOn.flowRegularity g c
  have stable (x) (hx : x ∈ ball 0 W) (t) (ht : t ∈ I) :=
    r.stableFlow (c.uIcc_subset ha ht) (mem_ball_zero_iff.mp hx).le
  have dot (x) (hx : x ∈ ball 0 W) (t) (ht : t ∈ I) :
      HasDerivAt (fun t => F t x) (v t (F t x)) t :=
    reg.speed o ⟨ha, ht, stable x hx t ht⟩
  have f : RegularOn (Function.uncurry F) (I ×ˢ ball 0 W) :=
    reg.reg.comp ((RegularOn.const a).prod RegularOn.id) fun q hq =>
      ⟨ha, hq.1, stable _ hq.2 _ hq.1⟩
  have chart := RegOn.chart g f isOpen_ball fun x hx t ht => (dot x hx t ht).hasDerivWithinAt
  have start : F a = id := funext fun _ => cflow_self
  refine ⟨W, w, F, f, fun x hx => ⟨cflow_self, fun t ht => ?_⟩⟩
  have sub := c.uIcc_subset ha ht
  have hx' := mem_ball_zero_iff.mpr hx
  have traj := (chart.traj hx').mono sub
  have small : ‖F a x‖ ≤ W := start ▸ hx.le
  refine ⟨dirDerivWithin_of_hasDerivAt (dot x hx' t ht), (r.norm sub traj small).trans
    (congrArg (fun y => max 1 ‖y‖) cflow_self), ?_, ?_⟩
  · rw [chart.det_eq c hx' (fun _ hs => d _ hs _) ha ht, start, jacobianWithin_id, Matrix.det_one]
  · refine (Matrix.norm_le_iff m).mpr fun i j => ?_
    rw [jacobianWithin_apply, dirDerivWithin_univ]
    apply (norm_le_pi_norm _ i).trans
    apply ((r.stable sub traj small).end_bound
      ((chart.jacobian c hx' (asymptoticUnitVec j)).mono sub)).trans
    simp [start, asymptoticUnitVec, Pi.norm_single]

lemma Shot.Ready.tight [NearlyInternal.ColKernelTheory] [HarmCol]
    {s : Shot} {W T τ} (h : s.Ready W T τ) :
    Raw.Tight (s.showtime T) s.vel (s.e.L ^ 2) := by
  refine tight_of_room isOpen_thicken (ordConnected_thicken ordConnected_Icc)
    h.playback.work (sq_nonneg _) h.room h.reg_vel (fun t ht x => ?_)
  have w := h.window ht
  exact (Raw.velocity_div w.reg w.support ((s.p.play.prog_regular t).regAt univ_mem) s.u).trans
    (s.p.play.prog_cdiv _ _)

end

/-!
## The exterior view

Outside the region occupied by the motion, observe the field by integrating
in label coordinates. This gives the disc dependence there, hence also the
full time-width jets. This is *not* an application of a disc principle
to Leray in physical coordinates, since there parameter analyticity would
be on too small a disc.

This file completes the one-shot theorem.
-/

section
variable [Scale]

/-! ### Kernel disc -/

namespace Exterior

private lemma ne_zero {x : AsymptoticVector3} (hx : 1 < ‖x‖) : x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans hx)

lemma minus {x y : AsymptoticVector3} (hx : 1 < ‖x‖) (hy : ‖y‖ ≤ 1) : 1 < ‖x - y‖ := by
  by_contra hn
  exact hx.not_ge (um_pass (not_lt.mp hn) hy)

private lemma region : DiscRegion 𝓡 {x : AsymptoticVector3 | 1 < ‖x‖} {v | ‖v‖ ≤ 1} where
  nhds := um_box_mem_nhds zero_lt_one
  add_smul x v hx hv z hz := by
    rw [← sub_neg_eq_add]
    apply minus hx
    rw [norm_neg]
    exact um_smul_left hz.le hv

variable [NearlyInternal.ColKernelTheory]

private lemma kernel_disc {s K} (h : NearlyInternal.IsCKernel s K) (hs : s ≤ 3) :
    DiscMap 𝓡 {x : AsymptoticVector3 | 1 < ‖x‖} {v | ‖v‖ ≤ 1} (NearlyInternal.cKernel K) 1 := by
  refine .of_cjet region (h.regOn.mono fun _ hx => ne_zero hx) fun x hx => ?_
  refine ((PressureFeedback.Moments.kernelJet h (ne_zero hx)).mono_set
    (PressureFeedback.Moments.steps_sub (le_of_lt hx))).mono ?_
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hx) (sub_nonpos.mpr hs)

variable (i j : Fin 3)

def kernel := NearlyInternal.cKernel (partialDeriv i (partialDeriv j (newtonKernel 0)))

/-- Test vector against label one-form. -/
def weight (x y : AsymptoticVector3) (D : AsymptoticMatrix3) : AsymptoticVector3 :=
  kernel i j (x - y) • D.adjugate.col j

variable {x : AsymptoticVector3}

lemma regular_kernel (hx : 1 < ‖x‖) {y} (hy : Regular y) (hp : ∀ p : AsymptoticVector3, ‖y p‖ ≤ 1) :
    Regular (fun p => kernel i j (x - y p)) :=
  ((NearlyInternal.newtonianPotential_isCKernel.partialDeriv j).partialDeriv i).regOn.comp
    ((RegularOn.const x).sub hy)
    fun _ _ => ne_zero (minus hx (hp _))

lemma regular_weight (hx : 1 < ‖x‖) {y D} (hy : Regular y) (hp : ∀ p : AsymptoticVector3, ‖y p‖ ≤ 1)
    (hd : Regular D) : Regular (fun p => weight i j x (y p) (D p)) :=
  (regular_kernel i j hx hy hp).smul (hd.adjugate.col j)

lemma disc_weight (hx : 1 < ‖x‖) {y : 𝓡 → AsymptoticVector3} {D A} (hy : BDisc y 1) (hd : BDisc D A) :
    BDisc (fun z => weight i j x (y z) (D z)) (A ^ 2) := by
  have hm := kernel_disc
    ((NearlyInternal.newtonianPotential_isCKernel.partialDeriv j).partialDeriv i) (by norm_num)
  have hk : BDisc (fun z => kernel i j (x - y z)) 1 :=
    hm.bdisc_apply region hy.neg (minus hx (hy.norm_le (by simp)))
  have col : Disc (fun z => (D z).adjugate.col j) :=
    Disc.pi fun k => hd.disc.adjugate.entry k j
  refine (hk.disc.smul col).bdisc fun z hz => ?_
  refine um_smul_left (hk.norm_le hz) ?_
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg A)).mpr fun k =>
    ((D z).adjugate.norm_entry_le_entrywise_sup_norm).trans ((norm_adjugate_le _).trans ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (hd.norm_le hz) 2

end Exterior

open Exterior

namespace Still

def test (F : Still) (i j) (x) (b) (p) :=
  weight i j x (F.Y b p) (jacobianWithin univ (F.Y b) p) ⬝ᵥ F.c.w.N b p

namespace Fine

variable {F : Still} {e} (h : F.Fine e) (i j : Fin 3) {x : AsymptoticVector3}
include h

lemma tube_N (b) : InTube (F.c.w.N b) (1 / 2) := h.valid.choose_spec.supp_N b

lemma supp_test (x) (b) : InTube (F.test i j x b) (1 / 2) :=
  .of_zero fun p hp => by rw [test, (h.tube_N b).eq_zero hp, dotProduct_zero]

private lemma ni_comp (b) : NearlyInternal (Chart.components F.Y F.c.w.N b) := by
  apply niOn_split_mask e.band.ni
  · exact ((h.chart.reg_invJac b).ni.mono (fun _ hp => tube34 (e.supp hp.2))).transpose.mulVec
      ((h.state.bN b).ni.mono (subset_univ _))
  · exact (NearlyInternalOn.const 0).congr fun p hp => (Chart.supp_components (h.tube_N b)).eq_zero
      fun hm => hp.2 (e.one (tube_mono (by norm_num) hm))

omit h in
private lemma weight_eq {D : AsymptoticMatrix3} (hd : 0 < D.det) (x y n) :
    |D.det| • (kernel i j (x - y) * ((D⁻¹)ᵀ *ᵥ n) j) =
      weight i j x y D ⬝ᵥ n := by
  rw [weight, smul_dotProduct, abs_of_pos hd, Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_left_comm, mul_inv_cancel_left₀ hd.ne']
  rfl

variable [NearlyInternal.ColKernelTheory]

lemma regular_test (hx : 1 < ‖x‖) (b) : Regular (F.test i j x b) :=
  (regular_weight i j hx (h.chart.reg b) (h.pos b) ((h.chart.reg b).cjac uniqueDiffOn_univ)).dot
    (h.state.bN b).reg

lemma exterior (hx : 1 < ‖x‖) :
    F.raw.b x i = ∑ j, ∑ b, spoolIntegral (F.test i j x b) := by
  have supp : Function.support F.m ⊆ closedBall 0 1 := by
    intro y hy
    obtain ⟨b, p, _, rfl⟩ := Chart.mem_image_iff.mp <| Chart.supp_impulse' h.tube_N hy
    exact mem_closedBall_zero_iff.mpr (h.pos b p)
  have bd : BoundedSupport F.m := Raw.Proof.bounded supp
  have off : x ∉ tsupport F.m := fun hm => hx.not_ge
    (mem_closedBall_zero_iff.mp (closure_minimal supp isClosed_closedBall hm))
  rw [h.b]
  refine (NearlyInternal.cLeray_off h.regular_m bd off i).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  let f (b p) := kernel i j (x - F.Y b p) * Chart.components F.Y F.c.w.N b p j
  have ni (b) : NearlyInternal (f b) :=
    (regular_kernel i j hx (h.chart.reg b) (h.pos b)).ni.mul ((h.ni_comp b).apply j)
  have per (b) : Function.Periodic (f b) (asymptoticUnitVec 2) := by
    have g := h.chart.components_periodic h.state b 1 cInt.one_mem
    rw [one_smul] at g
    exact fun p => by unfold f; rw [g, h.chart.periodic]
  have sup (b) : InTube (f b) (1 / 2) := .of_zero fun p hp => by
    simp [f, (Chart.supp_components (h.tube_N b)).eq_zero hp]
  have eq : (fun y => kernel i j (x - y) * F.m y j) = Chart.push F.Y f := by
    funext y
    change _ * Chart.push F.Y (Chart.components F.Y F.c.w.N) y j = _
    unfold Chart.push
    split
    next he =>
      unfold f
      rw [he.choose_spec.choose_spec.2]
    · simp
  change spaceIntegral (fun y => kernel i j (x - y) * F.m y j) = _
  rw [eq, h.chart.integral_push ni per (fun b => (sup b).mono (by norm_num))]
  refine Finset.sum_congr rfl fun b _ => congrArg spoolIntegral (funext fun p => ?_)
  by_cases hp : p ∈ tube (1 / 2)
  · exact weight_eq _ _ (h.sign b (tube_mono (by norm_num) hp)) _ _ _
  · rw [(sup b).eq_zero hp, (h.supp_test i j x b).eq_zero hp, smul_zero]

end Fine
end Still

/-- Small transverse support, for spool integrals. -/
structure Roll (f : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular f
  tube : InTube f (1 / 2)

namespace Roll

variable {f : AsymptoticVector3 → 𝓡} (h : Roll f)
include h

lemma unit : InTube f 1 := h.tube.mono (by norm_num)

lemma slice (t) : Spaceable (fun y => f (mk3 y t)) :=
  h.unit.spaceable_slice h.reg.ni t

lemma total : NearlyInternalOn (fun t => spaceIntegral fun y => f (mk3 y t)) (uIcc 0 1) :=
  (h.unit.ni_slice h.reg.ni).mono (subset_univ _)

omit h in
lemma disc {g : 𝓡 → AsymptoticVector3 → 𝓡} {A}
    (hg : ∀ z, ‖z‖ < 1 → Roll (g z))
    (hd : ∀ p, BDisc (fun z => g z p) A) :
    Disc (fun z => spoolIntegral (g z)) :=
  (BDisc.ci (fun t _ =>
    BDisc.spaceIntegral zero_le_one (fun y => hd (mk3 y t))
      (fun z hz => ((hg z hz).slice t).1) (fun z hz => (hg z hz).unit.slice_off t))
    (fun z hz => (hg z hz).total)).disc

end Roll

variable [NearlyInternal.ColKernelTheory]

namespace Scan

variable {e S T F} (h : Scan e S T F)
include h

lemma exterior {t} (ht : t ∈ S) {v : 𝓡} (hv : ‖v‖ ≤ T) {x} (hx : 1 < ‖x‖) :
    Disc (fun z => (F (t + z * v)).raw.b x) := by
  have g {z : 𝓡} (hz : ‖z‖ < 1) := h.fine (h.region.add_smul ht (mem_closedBall_zero_iff.mpr hv) hz)
  refine Disc.pi fun i => Disc.congr ?_ fun z hz => ((g hz).exterior i hx).symm
  refine Disc.sum _ (fun j _ => Disc.sum _ (fun b _ =>
    Roll.disc (fun z hz => ⟨(g hz).regular_test i j hx b, (g hz).supp_test i j x b⟩)
      (A := (e.R⁻¹⁻¹ * 1) ^ 2 * e.R) ?_))
  intro p
  have y := h.Y b
  have w := disc_weight i j hx (y.bdisc h.region ht hv p)
    ((y.cjac h.region).bdisc h.region ht hv p)
  have n := (h.n b).bdisc h.region ht hv p
  exact (w.disc.dot n.disc).bdisc fun z hz =>
    (norm_dotProduct_le ..).trans
      (mul_le_mul (w.norm_le hz) (n.norm_le hz) (norm_nonneg _) (sq_nonneg _))

lemma exterior_jet {t} (ht : t ∈ S) {x} (hx : 1 < ‖x‖) :
    JetBound (closedBall 0 T) (fun t => (F t).raw.b x) t e.price := by
  have r := Raw.regularOn_b (f := fun t => (F t).raw) h.region.isOpen h.reg
    (fun _ ht => (h.fine ht).confinement)
  have ni := (r.holdRight (mem_univ x)).ni
  have bd {t} (ht : t ∈ S) : ‖(F t).raw.b x‖ ≤ e.price :=
    (h.fine ht).b_bound (h.window ht).reg.fst (fun y => (h.jet ht y).fst.norm) x
  refine DiscMap.cjet ?_ h.region ni ht
  exact fun _ ha _ hv => (h.exterior ha (mem_closedBall_zero_iff.mp hv) hx).bdisc
    fun z hz => bd (h.region.add_smul ha hv hz)

end Scan

end

open Asymptotic.Wind

variable [Scale] [NearlyInternal.ColKernelTheory]

lemma Cassette.Plot.project {p e u W T} {r : 𝓡 → Cassette} (hr : Cassette.Plot r)
    (h : ∀ z, ‖z‖ < 1 → ∃ τ, (Shot.mk p e u (r z)).Ready W T τ)
    {t} (ht : t ∈ thicken T p.line.span) : Projection p e u r t := by
  have g := Shot.param_scan hr h ht
  have zero : (0 : 𝓡) ∈ {z | ‖z‖ < 1} := by simp
  exact {
    plot := hr.atTime h ht
    motion := fun b x => by simpa using! (g.Y b).line zero norm_one.le x
    exterior := fun hx => by simpa using! g.exterior zero norm_one.le hx
    raw := fun hd x => (g.disc zero hd x).congr fun z _ => by rw [zero_add, mul_comm z]; rfl
  }

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
