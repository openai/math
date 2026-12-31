module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Stream.RaysAtlas
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.RaysSeed
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailPolar
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Stream

/-!
# Through transport, TT and fixed-fleet solvers

From the pointwise polarization law apply `PolarODE` twice:
* directly in Eulerian lane time;
* along a polar spoke with amplitude rate and flux renormalized
  for regularity through the vertex. Checking `PolarLaw` for these
  data at the vertex needs no singular ODE; all data here are
  continuous so we may simply take limits of the pointwise identities.

Here the lane-time result uses `Surround`, common to several
propagation engines. The spoke result is on one inlet.

Then, realize joint local/overlap seed data for a node. This is where
the incident profile and the controller device are chosen (from
`Quart.Theory`) in the fixed-fleet application. Also for that
application, we finish the phase solver (incoming pocket).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar SmoothBranching.Stab.Laser.Polar.Stream

open _root_.Set _root_.Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ GlobalK SmoothBranching.Stab.Laser.Ray Branching.Stab.Port SmoothBranching.Stab.Port Reef
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open EAlg.Reduced

/-! ## Frame of polar data along a ray -/

structure RayData where
  u : ℝ → Ten ℝ
  k : ℝ → V 4
  rate : ℝ → MatAmp
  flux : ℝ → ℝ

namespace RayData

variable (D : RayData)

structure OK (t : ℝ) : Prop where
  good : Good (D.u t)
  cov : D.k t ≠ 0
  base : ContDiffAt ℝ ∞ D.u t
  k : ContDiffAt ℝ ∞ D.k t
  rate : ContinuousAt D.rate t
  flux : ContDiffAt ℝ ∞ D.flux t
  pos : 0 < D.flux t

def Q (t : ℝ) := proj2 (D.u t) (D.k t)
def S (t : ℝ) := tt (D.u t)
def r (t : ℝ) := deriv D.flux t / D.flux t

def Law (t : ℝ) := PolarLaw (D.Q t) (D.S t) (deriv D.Q t) (deriv D.S t) (D.rate t) (D.r t)

variable {D} {t : ℝ}

namespace OK

variable (h : D.OK t)
include h

theorem q : ContDiffAt ℝ ∞ D.Q t := proj2_cd h.base h.k h.good h.cov
theorem s : ContDiffAt ℝ ∞ D.S t := tt_cd h.base h.good
theorem scalar : ContinuousAt D.r t :=
  (h.flux.derivWithin (m := ∞) (by decide)).continuousAt.div h.flux.continuousAt h.pos.ne'

theorem dq : ContinuousAt (deriv D.Q) t :=
  (h.q.derivWithin (m := ∞) (by decide)).continuousAt

theorem close (he : ∀ᶠ x in 𝓝[>] t, D.Law x) : D.Law t := by
  have l : 𝓝[>] t ≤ 𝓝 t := nhdsWithin_le_nhds
  have q := h.q.continuousAt.tendsto.mono_left l
  have s := h.s.continuousAt.tendsto.mono_left l
  have dq := h.dq.tendsto.mono_left l
  have ds := (h.s.derivWithin (m := ∞) (by decide)).continuousAt.tendsto.mono_left l
  have a := h.rate.tendsto.mono_left l
  have r := h.scalar.tendsto.mono_left l
  have p := (tendsto_const_nhds (x := 1)).sub q
  exact ⟨tendsto_nhds_unique_of_eventuallyEq ((dq.add (q.matrix_mul a)).matrix_mul p)
      tendsto_const_nhds (he.mono fun _ g => g.lor),
    tendsto_nhds_unique_of_eventuallyEq ((p.matrix_transpose.matrix_mul
      (((ds.add (a.matrix_transpose.matrix_mul s)).add (s.matrix_mul a)).sub (r.smul s))).matrix_mul p)
      tendsto_const_nhds (he.mono fun _ g => g.intensity)⟩

theorem amp {A : Ten ℂ} : lorOK (D.u t) (D.k t) A ↔
    D.Q t *ᵥ reVec A = 0 ∧ D.Q t *ᵥ imVec A = 0 := by
  rw [← reVec_cmul, ← imVec_cmul, lorOK_proj_iff h.good h.cov, ← Q]
  exact ⟨fun g => ⟨by rw [g, map_zero], by rw [g, map_zero]⟩, fun g =>
    vec_ext (by rw [g.1, map_zero]) (by rw [g.2, map_zero])⟩

end OK

def RealAmp (D : RayData) (I : Set ℝ) (A : ℝ → Ten ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt A (D.rate t *ᵥ A t) I t

def Amp (D : RayData) (I : Set ℝ) (A : ℝ → Ten ℂ) : Prop :=
  D.RealAmp I (fun t => reVec (A t)) ∧ D.RealAmp I (fun t => imVec (A t))

theorem Amp.mk {I : Set ℝ} {A : ℝ → Ten ℂ}
    (h : ∀ t ∈ I, HasDerivWithinAt A (cmul (D.rate t) (A t)) I t) :
    D.Amp I A :=
  ⟨fun t ht => reVec_cmul (D.rate t) (A t) ▸ reVec.hasFDerivAt.comp_hasDerivWithinAt t (h t ht),
   fun t ht => imVec_cmul (D.rate t) (A t) ▸ imVec.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)⟩

theorem propagate {I : Set ℝ} (hi : IsPreconnected I)
    (h : ∀ t ∈ I, D.OK t ∧ D.Law t)
    {A B : ℝ → Ten ℂ} (ha : D.Amp I A) (hb : D.Amp I B)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (a : lorOK (D.u s) (D.k s) (A s)) (b : lorOK (D.u s) (D.k s) (B s)) :
    lorOK (D.u t) (D.k t) (A t) ∧ lorOK (D.u t) (D.k t) (B t) ∧
    pairTT (D.u t) (A t) (B t) = (D.flux t / D.flux s) • pairTT (D.u s) (A s) (B s) ∧
    intensity (D.u t) (A t) (B t) = D.flux t / D.flux s * intensity (D.u s) (A s) (B s) := by
  have ode : PolarODE I D.Q D.S (deriv D.Q) (deriv D.S) D.rate D.r :=
    ⟨hi, fun _ hx => (h _ hx).1.rate.continuousWithinAt,
      fun _ hx => (h _ hx).1.scalar.continuousWithinAt,
      fun _ hx => ((h _ hx).1.q.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt,
      fun _ hx => ((h _ hx).1.s.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt,
      fun _ hx => (h _ hx).1.dq.continuousWithinAt, fun _ hx => (h _ hx).2⟩
  have e : D.flux t / D.flux s = Real.exp (∫ u in s..t, D.r u) := by
    refine (div_eq_iff (h _ hs).1.pos.ne').mpr (solve_rate_ode hi ode.cr ?_ hs ht)
    intro x hx
    rw [r, smul_eq_mul, div_mul_cancel₀ _ (h _ hx).1.pos.ne']
    exact ((h _ hx).1.flux.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt
  obtain ⟨ar, ai⟩ := (h _ hs).1.amp.mp a
  obtain ⟨br, bi⟩ := (h _ hs).1.amp.mp b
  rw [(h _ ht).1.amp, (h _ ht).1.amp, e]
  refine ⟨⟨ode.lor ha.1 hs ht ar, ode.lor ha.2 hs ht ai⟩,
    ⟨ode.lor hb.1 hs ht br, ode.lor hb.2 hs ht bi⟩, Complex.ext ?_ ?_, ?_⟩
  · rw [Complex.smul_re, smul_eq_mul, pairTT_re, pairTT_re, ← S, ode.intensity ha.1 hb.1 hs ht ar br,
      ode.intensity ha.2 hb.2 hs ht ai bi, ← mul_sub, mul_left_comm, ← S]
  · rw [Complex.smul_im, smul_eq_mul, pairTT_im, pairTT_im, ← S, ode.intensity ha.1 hb.2 hs ht ar bi,
      ode.intensity ha.2 hb.1 hs ht ai br, ← mul_add, mul_left_comm, ← S]
  · rw [intensity_eq, intensity_eq, ← S, ode.intensity ha.1 hb.1 hs ht ar br,
      ode.intensity ha.2 hb.2 hs ht ai bi, ← mul_add, mul_left_comm, ← S]

private theorem scale {Q S dQ dS A : MatAmp} {r : ℝ} (h : PolarLaw Q S dQ dS A r)
    (hq : Q * Q = Q) (v z : ℝ) :
    PolarLaw Q S (v • dQ) (v • dS) (z • 1 + v • A) (2 * z + v * r) := by
  constructor
  · rw [mul_add, add_left_comm, Matrix.mul_smul, mul_one, Matrix.mul_smul, ← smul_add,
      add_mul, Matrix.smul_mul, Matrix.smul_mul, h.lor, mul_sub, hq, mul_one]
    simp
  · have e : v • dS + (z • (1 : MatAmp) + v • A)ᵀ * S + S * (z • 1 + v • A) -
        (2 * z + v * r) • S = v • (dS + Aᵀ * S + S * A - r • S) := by
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
        add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, mul_add, Matrix.mul_smul,
        Matrix.mul_smul, mul_one]
      module
    rw [e, Matrix.mul_smul, Matrix.smul_mul, h.intensity, smul_zero]

variable {K : Surround} {x : V 4}

lemma tc (h : K.Works x) : (K.lc x).tc (K.k x) ≠ 0 := by
  have g := h.base_good.goodA
  let e : V 4 := Pi.single 0 1
  have he : bil (psym (K.base x)) e e < 0 := by simp [e, bil, g.2]
  rw [LC.tc, LC.vec, show (K.lc x).a = psym (K.base x) from rfl, g.1.isSymm.eq, Matrix.add_mulVec]
  intro hz
  rw [Pi.neg_apply, neg_eq_zero, Pi.add_apply, ← two_mul, mul_eq_zero] at hz
  have a : bil (psym (K.base x)) e (K.k x) = 0 := by simp [e, bil, hz.resolve_left (by norm_num)]
  exact (g.1.perp_pos he a h.cov).ne' h.eik.self_of_nhds

lemma lc_cd (h : K.Works x) : ContDiffAt ℝ ∞ K.lc x :=
  ((Reduced.form_smoothAt h.base_good).lin (z := K.state x)).comp (f := K.state) x
    (h.param_cd.prodMk (j2_cd h.base_cd (by decide)))

lemma k_cd (h : K.Works x) : ContDiffAt ℝ ∞ K.k x :=
  (j1_cd h.φ_cd (by decide)).snd

lemma rate_cd (h : K.Works x) : ContDiffAt ℝ ∞ K.rate x :=
  (LC.phaseRate_cd (z := (K.lc x, jCov K.φ x)) (tc h)).comp
    (f := fun x => (K.lc x, jCov K.φ x)) x
    ((lc_cd h).prodMk ((k_cd h).prodMk (hess_cd h.φ_cd (by decide))))

variable [PolarAPI]

theorem law {X : ℝ → V 4} {f : ℝ → ℝ} {v z : ℝ}
    (H : K.Works (X t))
    (dx : HasDerivAt X (v • K.velocity (X t)) t)
    (df : HasDerivAt f (z * f t) t) (hf : f t ≠ 0)
    (e : ∀ᶠ r in 𝓝 t, D.u r = K.base (X r) ∧ D.k r = K.k (X r) ∧
      D.flux r = f r ^ 2 * K.flux (X r))
    (hrate : D.rate t = z • 1 + v • K.rate (X t)) : D.Law t := by
  have hp := H.base_cd
  have hg := H.base_good
  have hk := H.cov
  let P := fun y => proj2 (K.base y) (K.k y)
  let T := fun y => tt (K.base y)
  have eq : D.Q =ᶠ[𝓝 t] P ∘ X := e.mono fun _ h => by rw [Q, h.1, h.2.1]; rfl
  have es : D.S =ᶠ[𝓝 t] T ∘ X := e.mono fun _ h => by rw [S, h.1]; rfl
  have q : ContDiffAt ℝ ∞ P (X t) := proj2_cd hp (k_cd H) hg hk
  have w : ContDiffAt ℝ ∞ T (X t) := tt_cd hp hg
  have r : D.r t = 2 * z + v * ttRate (K.state (X t)) (jCov K.φ (X t)) := by
    have d := (H.flux_cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t dx
    rw [map_smul, H.flux_rate, smul_eq_mul] at d
    have h := ((df.pow 2).mul d).congr_of_eventuallyEq (f₁ := D.flux) (e.mono fun _ h => h.2.2)
    rw [RayData.r, h.deriv, e.self_of_nhds.2.2]
    apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ hf)
      H.pos.ne')).mpr
    simp only [Function.comp_apply, Pi.pow_apply]
    ring
  rw [Law, hrate, r, eq.self_of_nhds, es.self_of_nhds, eq.deriv_eq, es.deriv_eq,
    ((q.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t dx).deriv,
    ((w.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t dx).deriv,
    map_smul, map_smul]
  exact scale (Reduced.polar (K.param _) (hp.of_le (by decide))
    (H.φ_cd.of_le (by decide))
    hg hk H.eik) (proj2_idem hg hk) v z

theorem ttAPI : TTAPI where
  propagate K X _ hi hp cd dx _ _ ha hb _ _ ht hu := by
    let D : RayData := ⟨K.base ∘ X, K.k ∘ X, K.rate ∘ X, K.flux ∘ X⟩
    refine propagate (D := D) hi ?_ (.mk ha) (.mk hb) ht hu
    intro r hr
    have h := hp r hr
    have hc := cd r hr
    refine ⟨⟨h.base_good, h.cov, h.base_cd.comp r hc, (k_cd h).comp r hc,
      ((rate_cd h).comp r hc).continuousAt, h.flux_cd.comp r hc, h.pos⟩, ?_⟩
    refine law (f := fun _ => 1) (v := 1) (z := 0) h ?_ ?_ one_ne_zero
      (.of_forall fun _ => ⟨rfl, rfl, by rw [one_pow, one_mul]; rfl⟩) ?_
    · rw [one_smul]; exact dx r hr
    · rw [zero_mul]; exact hasDerivAt_const ..
    · rw [zero_smul, one_smul, zero_add]; rfl

end RayData

/-! ## On a polar spoke -/

namespace Room

variable {R : Room} {u : SkyPt} {r : ℝ}

theorem Valid.k_face (G : R.Valid) (hu : Dome R.d u) :
    R.f.cone.k (R.trail (u, 0)) = R.f.domeCov u := by
  have ht := hu.1.trans_le G.top
  rw [G.trail_zero hu, Cove.domeCov, ← G.g.k_face ht hu.2, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, mul_inv_mat, Matrix.transpose_one, Matrix.one_mulVec]
  exact G.g.jacmat_chart_det (by simpa [dia])

namespace Trip

theorem right_step (h : R.Trip u r) : ∀ᶠ t in 𝓝[>] r, R.Step u t := by
  filter_upwards [self_mem_nhdsWithin, h.near.filter_mono nhdsWithin_le_nhds] with t ht hn
  have ht' := h.nonneg.trans_lt ht
  exact ⟨hn ht'.le, ht'⟩

theorem deriv_lift (h : R.Trip u r) :
    HasDerivAt (fun t => R.liftM (u, t)) (R.rate (u, r) * R.liftM (u, r)) r := by
  have p : ContDiffAt ℝ ∞ (fun t => (u, t)) r := contDiffAt_const.prodMk contDiffAt_id
  have hc := h.lift_cd.comp r p
  have he := tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] r)
    ((hc.derivWithin (m := ∞) (by decide)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((h.rate_cd.comp r p).continuousAt.tendsto.matrix_mul hc.continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds) (h.right_step.mono fun _ ht => ht.lift_deriv.deriv)
  exact he ▸ (hc.differentiableAt (by decide)).hasDerivAt

end Trip

variable (R)

def castTT (q : VisitPt) (A : Ten ℂ) : Ten ℂ :=
  q.2⁻¹ • cmul (R.liftM q) A

def recv (q : VisitPt) (A : Ten ℂ) : Ten ℂ :=
  q.2 • cmul (R.liftM q)⁻¹ A

variable {R}

namespace Step

variable (h : R.Step u r)
include h

private theorem get_recv (A : Ten ℂ) :
    cmul (R.liftM (u, r)) (R.recv (u, r) A) = r • A := by
  rw [recv, ← Complex.coe_smul, map_smul, Complex.coe_smul, ← cmul_mul, mul_inv_mat h.lift_det, cmul_one]

theorem castTT_recv (A : Ten ℂ) :
    R.castTT (u, r) (R.recv (u, r) A) = A := by
  rw [castTT, h.get_recv, inv_smul_smul₀ h.pos.ne']

end Step

private theorem harmon_mulVec {b : ℝ → Ten ℝ} (hb : Continuous b) (M : MatAmp) :
    harmon 1 (fun t => M *ᵥ b t) = cmul M (harmon 1 b) := by
  funext i
  simp only [harmon, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [harm_sum (u := fun j t => (M i j : ℂ) * b t j), cmul_coord]
  · simp only [harm_const_mul, harmon, Complex.real_smul]
  · exact fun j _ => continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_apply j).comp hb))

theorem Step.stream_harmon (h : R.Step u r)
    {b : Screen} (hb : Continuous (fun θ => b (u, θ))) :
    harmon 1 (fun θ => R.f.stream R.side b (R.localPt (u, r), θ)) =
      R.castTT (u, r) (harmon 1 (fun θ => b (u, θ))) := by
  simp only [Cove.stream_apply, h.rz_eq, h.origin_eq]
  rw [harmon_smul, harmon_mulVec hb]
  rfl

namespace Step

variable (h : R.Step u r)
include h

theorem position_vel :
    HasDerivAt (fun t => R.position (u, t))
      ((R.delay (u, r) * R.f.tc R.side (R.position (u, r))) •
       R.f.velocity R.side (R.position (u, r))) r := by
  rw [Cove.velocity, LC.vel, mul_smul]
  erw [smul_inv_smul₀ h.tc_pos.ne']
  exact h.position_deriv

theorem rate :
    R.rate (u, r) = r⁻¹ • 1 + (R.delay (u, r) * R.f.tc R.side (R.position (u, r))) •
      R.f.rate R.side (R.position (u, r)) := by
  rw [Cove.rate, LC.phaseRate, mul_smul]
  erw [smul_inv_smul₀ h.tc_pos.ne']
  refine smul_right_injective _ h.pos.ne' ?_
  dsimp only
  rw [smul_add, smul_inv_smul₀ h.pos.ne']
  exact h.pot.symm

theorem eik :
    let x := R.position (u, r)
    let k := R.f.k R.side x
    bil (psym (R.f.base x)) k k = 0 := by
  change bil (R.f.lc _).a (R.cov (u, r)).1 (R.cov (u, r)).1 = _
  rw [h.cov_eq, h.g.psym_eq h.zone, bil, Matrix.smul_mulVec, dotProduct_smul, ← bil]
  exact (congrArg _ (h.g.star.wav h.polar_max).null).trans (smul_zero _)

end Step

lemma Trip.cov_ne (h : R.Trip u r) : R.cone.k (R.trail (u, r)) ≠ 0 := by
  have hn := (h.g.star.wav h.polar_max).neg
  intro he
  change _ < 0 at hn
  simp [show R.f.cone.k _ = _ from he] at hn

end Room

open Room

structure Lens where
  q : Inlet
  s : Half
  d : ℝ
  l : Label
  g : q.Core
  hf : q.FluxOK
  hl : l ∈ q.labels

namespace Lens

variable (P : Lens) {r : ℝ}

def R := Jetty.room P.q P.s P.d
def u := domePoint P.l

def field : Surround := ⟨P.q.c.base, P.q.c.param, P.q.c.φ P.s, P.q.flux⟩

def data : RayData where
  u r := P.R.f.base (P.R.position (P.u, r))
  k r := P.R.cone.k (P.R.trail (P.u, r))
  rate r := P.R.rate (P.u, r)
  flux r := P.q.density (P.l, P.R.side.sign * r)

lemma on_lane (h : P.R.Step P.u r) : P.q.On P.s P.l (P.R.position (P.u, r)) :=
  Jetty.onStep P.g P.hl h

lemma k_lane (h : P.R.Step P.u r) : P.data.k r = P.field.k (P.R.position (P.u, r)) := h.cov_eq.symm

lemma works (h : P.R.Step P.u r) : P.field.Works (P.R.position (P.u, r)) where
  base_good := h.g.base_good h.zone
  base_cd := h.g.base_cd h.zone
  param_cd := h.g.param_cd h.zone
  φ_cd := Jetty.φ_cd P.g (P.on_lane h)
  cov := (h.cov_eq.trans_ne h.cov_ne)
  eik := by
    filter_upwards [P.g.near_on (P.on_lane h)] with x hx
    obtain ⟨_, hr, e⟩ := Jetty.atStep P.g hx le_rfl hx.mem
    rw [e]; exact hr.eik
  flux_cd := P.hf.cd (P.on_lane h)
  pos := P.hf.pos (P.on_lane h)
  flux_rate := P.hf.rate (P.on_lane h)

lemma flux_zero : P.data.flux 0 = skyDir P.l.2 2 := by simp [data, Inlet.density]

lemma flux (h : P.R.Step P.u r) :
    P.data.flux r = r ^ 2 * P.q.flux (P.R.position (P.u, r)) := by
  simp only [data, Inlet.density]
  have a : |P.R.side.sign * r| = r := by rw [abs_mul, P.R.side.abs_sign, abs_of_pos h.pos, one_mul]
  rw [ite_eq_right (abs_pos.mp (a.trans_gt h.pos)), ←sq_abs (P.R.side.sign * r), a]
  rfl

lemma launch (h : P.R.Trip P.u r) :
    P.R.cone.launch (P.R.trail (P.u, r)) = P.l.pnt (P.R.trail (P.u, r)).r := by
  rw [h.launch, h.trail_r]; rfl

lemma ok (h : P.R.Trip P.u r) : P.data.OK r := by
  have p : ContDiffAt ℝ ∞ (fun t => (P.u, t)) r := contDiffAt_const.prodMk contDiffAt_id
  refine ⟨h.g.base_good h.zone, h.cov_ne,
    (h.g.base_cd h.zone).comp (f := fun x => P.R.position (P.u, x)) r (h.position_cd.comp r p),
    (h.g.star.k_cd h.polar_max).comp (f := fun x => P.R.trail (P.u, x)) r (h.trail_cd.comp r p),
    (h.rate_cd.comp r p).continuousAt, ?_, ?_⟩
  · have hc := P.hf.density_cd h.polar_max P.hl (P.launch h)
    rw [h.trail_r] at hc
    exact hc.comp (f := fun t => (P.l, P.R.side.sign * t)) r
      (contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_id))
  · rcases h.nonneg.eq_or_lt with he|hr
    · rw [← he, P.flux_zero]
      exact skyDir_pos ((P.g.narrow P.hl).trans (by norm_num))
    rw [P.flux ⟨h, hr⟩]
    exact mul_pos (pow_pos hr _) (P.hf.pos (P.on_lane ⟨h, hr⟩))

lemma law [PolarAPI] (h : P.R.Step P.u r) : P.data.Law r := by
  refine RayData.law (X := fun t => P.R.position (P.u, t))
    (v := P.R.delay (P.u, r) * P.R.f.tc P.R.side (P.R.position (P.u, r)))
    (f := id) (z := r⁻¹) (P.works h) h.position_vel ?_
    h.pos.ne' (h.near_step.mono fun _ ht => ⟨rfl, P.k_lane ht, P.flux ht⟩) h.rate
  simpa [h.pos.ne'] using hasDerivAt_id r

lemma data_law [PolarAPI] (h : P.R.Trip P.u r) : P.data.OK r ∧ P.data.Law r :=
  ⟨P.ok h, (P.ok h).close (h.right_step.mono fun _ => P.law)⟩

private theorem amp_real (h : P.R.Trip P.u r) (A : Ten ℝ) :
    P.data.RealAmp (Icc 0 r) (fun t => P.R.liftM (P.u, t) *ᵥ A) := by
  intro t ht
  have d := (h.down ht).deriv_lift.matrix_mulVec (hasDerivAt_const t A)
  rw [Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_mulVec] at d
  exact d.hasDerivWithinAt

private theorem amp (h : P.R.Trip P.u r) (A : Ten ℂ) :
    P.data.Amp (Icc 0 r) (fun t => cmul (P.R.liftM (P.u, t)) A) := by
  simp only [RayData.Amp, reVec_cmul, imVec_cmul]
  exact ⟨P.amp_real h _, P.amp_real h _⟩

variable (h : P.R.Step P.u r)
include h

lemma u_zero : P.data.u 0 = P.R.f.base (P.R.f.center P.l.1) := by
  simp only [data, position, h.localPt_zero h.dome, chart,
    h.g.chart_center (h.dome.1.trans_le h.top)]
  rfl

lemma k_zero : P.data.k 0 = P.R.f.domeCov P.u := h.k_face h.dome

variable [PolarAPI]

theorem receive {A : Ten ℂ} :
    let x := P.R.position (P.u, r)
    let v := P.R.f.base (P.R.f.center P.l.1)
    let a := P.R.recv (P.u, r) A
    circular (P.R.f.base x) (P.field.k x) A → 0 < intensity (P.R.f.base x) A A →
      circular v (P.R.f.domeCov P.u) a ∧ 0 < intensity v a a := by
  dsimp only
  intro ha hp
  have am := P.amp h.toTrip (P.R.recv (P.u, r) A)
  have hh := RayData.propagate isPreconnected_Icc
    (fun _ ht => P.data_law (h.down ht)) am am (right_mem_Icc.mpr h.nonneg)
    (left_mem_Icc.mpr h.nonneg)
  rw [P.u_zero h, P.k_zero h, P.k_lane h, P.R.lift_zero, cmul_one, h.get_recv,
    intensity_smul_left, intensity_smul_right] at hh
  obtain ⟨al, -, ap, ai⟩ := hh (ha.1.real_smul _) (ha.1.real_smul _)
  refine ⟨⟨al, ap.trans ?_⟩, ai.symm ▸ ?_⟩
  · exact (congrArg _ (ha.real_smul _).2).trans (smul_zero _)
  · exact mul_pos (div_pos (P.ok (h.trip_zero h.dome)).pos (P.ok h.toTrip).pos)
      (mul_pos h.pos (mul_pos h.pos hp))

theorem transmit {A B : Ten ℂ} :
    let v := P.R.f.base (P.R.f.center P.l.1)
    let k := P.R.f.domeCov P.u
    let x := P.R.position (P.u, r)
    let y := skyDir P.l.2 2
    let a := P.R.castTT (P.u, r) A
    let b := P.R.castTT (P.u, r) B
    lorOK v k A → lorOK v k B →
      lorOK (P.R.f.base x) (P.field.k x) a ∧ lorOK (P.R.f.base x) (P.field.k x) b ∧
      (pairTT v A B = 0 → pairTT (P.R.f.base x) a b = 0) ∧
      ∀ Z, intensity v A B = y * Z → intensity (P.R.f.base x) a b = P.q.flux x * Z := by
  have hh := RayData.propagate isPreconnected_Icc
    (fun _ ht => P.data_law (h.down ht)) (P.amp h.toTrip A) (P.amp h.toTrip B)
    (left_mem_Icc.mpr h.nonneg) (right_mem_Icc.mpr h.nonneg)
  rw [P.u_zero h, P.k_zero h, P.k_lane h, P.R.lift_zero, cmul_one, cmul_one, P.flux h, P.flux_zero] at hh
  dsimp only [castTT]
  intro ha hb
  obtain ⟨la, lb, hp, hi⟩ := hh ha hb
  refine ⟨la.real_smul _, lb.real_smul _, fun e => ?_, fun Z e => ?_⟩
  · change pairTT (P.data.u r) _ _ = _
    rw [pairTT_real_smul_left, pairTT_real_smul_right, hp, e, smul_zero, smul_zero, smul_zero]
  · change intensity (P.data.u r) _ _ = _
    have hy := (P.ok (h.trip_zero h.dome)).pos
    rw [P.flux_zero] at hy
    rw [intensity_smul_left, intensity_smul_right, hi, e,
      ← mul_assoc (_ / _), div_mul_cancel₀ _ hy.ne', sq]
    simp only [mul_assoc, inv_mul_cancel_left₀ h.pos.ne']

end Lens

theorem transit [PolarAPI] : Transit where
  outgoing := Hotel.sends
  incoming := Dock.receives
  edge {_ _ _ _ _} G hd {_} _ hlt {_} hw := Dock.edge ⟨_, _, _, G, hd⟩ hlt hw
  smooth hw := joint hw
  homogeneous {_ _ _ _} s G hd {_} hb := Hotel.homogeneous ⟨_, s, _, G, hd⟩ hb
  transport_tt {q s d} g hf hd {l z} hz ha b c hb hc := by
    let P : Lens := ⟨q, s, d, l, g, hf, ha.small⟩
    have e : P.R.boarding z = (P.u, rz z) :=
      Prod.ext ((g.on_iff hd.top.le hz ha.small).mp ha) rfl
    have G : P.R.Valid := ⟨g.toCore, hd.top.le⟩
    have h := G.boarding_step hz
    rw [e] at h
    dsimp only
    rw [← G.right_inv hz, e]
    erw [h.stream_harmon hb, h.stream_harmon hc]
    exact P.transmit h

/-! ## Seeding -/

namespace Initial

open SmoothBranching.Stab.Port.Control

variable {K : Key} {i : Fin K.count} {v : SeamAmp}

theorem frame_cd (g : K.Core) (i : Fin K.count) :
    ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ (axisFrame K i) t ∧ Quart.Valid (axisFrame K i t) := by
  have h : |(0 : ℝ)| < K.fleet.maxT := by
    rw [abs_zero]
    exact mul_pos (by norm_num) g.geometry.L_pos
  filter_upwards [continuousAt_id.abs.eventually (eventually_lt_nhds h)] with t ht
  have hx : K.fleet.center i t ∈ K.zone := g.geometry.diamond i
    ⟨_, by simpa [dia] using ht, K.fleet.chart_center ..⟩
  have ax := g.geometry.axis i t ht
  let w := fun t : ℝ => (K.fleet.node i, t)
  have cw : ContDiffAt ℝ ∞ w t := contDiffAt_const.prodMk contDiffAt_id
  have cx : ContDiffAt ℝ ∞ (K.fleet.center i) t := ax.cd_center.comp (f := w) t cw
  exact ⟨((g.base_cd hx).comp t cx).prodMk (ax.cd_frame.comp (f := w) t cw),
    axisFrame_valid _ _ g ht⟩

def D0 (K : Key) := 8 * K.fleet.L
def hall (K : Key) (i : Fin K.count) := Jetty.room (K.inlet i) .back (D0 K)
abbrev tick (K : Key) (i : Fin K.count) := Jetty.gate (K.inlet i) .back

lemma gate (g : K.Core) {l : Label} (hl : l ∈ (K.inlet i).labels) :
    Jetty.Gate (K.inlet i) .back (D0 K) l :=
  Jetty.gate_ok (g.inlet i) _ ⟨le_rfl, mul_lt_mul_of_pos_right (by norm_num) g.geometry.L_pos⟩ hl

theorem normalize [Tram] [PolarAPI] (g : K.Core) (hv : SeamReady K i v) :
    let R := hall K i
    ∃ (B : Label → Ten ℂ) (c : Label → ℝ), Quart.Seed (axisFrame K i) B ∧
      (∀ᶠ l in 𝓝 0, ContDiffAt ℝ ∞ c l) ∧
      ∀ l, B l = c l • R.recv (domePoint l, tick K i l) (v l) := by
  intro R
  let f := axisFrame K i
  let A (l : Label) := R.recv (domePoint l, tick K i l) (v l)
  have hp : ∀ᶠ l in 𝓝 0,
      ContDiffAt ℝ ∞ A l ∧ circular (f l.1).1 (Quart.cov (f l.1) (skyDir l.2)) (A l) ∧
      0 < intensity (f l.1).1 (A l) (A l) := by
    filter_upwards [hv, K.fleet.labels_open.mem_nhds g.geometry.zero_label] with l hv hl
    have hl' := (K.inlet_labels i).symm ▸ hl
    have ga := gate g hl'
    let P : Lens := ⟨K.inlet i, .back, D0 K, l, g.inlet i, g.inlet_flux i, hl'⟩
    have h : P.R.Step P.u (tick K i l) := ga.step
    dsimp only at hv
    rw [← g.inlet_seam hl] at hv
    have mem := ga.onSeam.mem
    have e := grad_congr (g.phase_germ ((g.inlet_on mem).mp ga.onSeam) mem)
    rw [Fleet.k, e, ga.seam] at hv
    refine ⟨?_, P.receive h hv.2.1 hv.2.2⟩
    have cd := Jetty.gate_cd (g.inlet i) .back hl'
    have cp := ga.step.lift_cd.comp l ((Jetty.domePoint_cd (g.inlet i) hl').prodMk cd)
    exact cd.smul (cmul_cd (cp.matrix_inv ga.step.lift_det) hv.1)
  let c (l : Label) := (√(intensity (f l.1).1 (A l) (A l)))⁻¹
  have hc : ∀ᶠ l in 𝓝 0, ContDiffAt ℝ ∞ c l := by
    have cf : Tendsto Prod.fst (𝓝 (0 : Label)) (𝓝 0) := continuousAt_fst
    filter_upwards [cf.eventually (frame_cd g i), hp] with l h hp
    exact ((intensity_cd (h.1.comp l contDiffAt_fst).fst h.2.good hp.1 hp.1).sqrt
      hp.2.2.ne').inv (Real.sqrt_pos.mpr hp.2.2).ne'
  refine ⟨fun l => c l • A l, c, ⟨frame_cd g i, ?_⟩, hc, fun _ => rfl⟩
  filter_upwards [hc, hp] with l hc hp
  refine ⟨hc.smul hp.1, hp.2.1.real_smul _, ?_⟩
  dsimp only [c, f] at *
  rw [intensity_smul_left, intensity_smul_right, ← mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt hp.2.2.le, inv_mul_cancel₀ hp.2.2.ne']

variable {β : Budget} {δ r : Hy ℝ}

theorem duty_near (hδ : Narrow β δ) (hr : Narrow β r) {l : Hy Label}
    (hl : Ev (l ∈ duty δ r)) : Near (𝓝 0) l := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hδ.tiny.lt_mul he, hr.tiny.lt_mul he, hl] with k h g hl
  rw [abs_one, mul_one] at h g
  rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
  exact ⟨hl.1.trans_lt ((le_abs_self _).trans_lt h),
    hl.2.trans_lt ((le_abs_self _).trans_lt g)⟩

theorem tame_cut (hδ : Narrow β δ) (hr : Narrow β r) {a : Hy (Label → ℝ)}
    (ha : Control.Tame β a) (hs : Ev (∀ l, a l ≠ 0 → l ∈ duty δ r))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Label → E} (hb : ∀ᶠ l in 𝓝 0, ContDiffAt ℝ ∞ b l) (l : Hy Label) :
    TameAt β (fun l => a l • b l) l := by
  by_cases hm : Ev (l ∈ duty δ r)
  · have h : TameAt β a l :=
      ⟨ha.jets l, fun _ => ha.cd.mono fun g => g.contDiffAt⟩
    simpa only [mul_one] using h.smul (JAt.of_near hb (duty_near hδ hr hm))
  refine JAt.zero.congr ?_
  filter_upwards [ev_not.mpr hm, hs] with k hm hs
  have hc : IsClosed (duty δ r) :=
    (isClosed_le continuous_fst.abs continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const)
  filter_upwards [hc.isOpen_compl.mem_nhds hm] with y hy
  have hz : a y = 0 := by_contra fun h => hy (hs y h)
  rw [hz, zero_smul]

structure Casting (K : Key) (i : Fin K.count)
    (β : Budget) (δ r : Hy ℝ) (D : Hy Device)
    (v : SeamAmp) (a : Hy SeamAmp) (bump : Hy (Label → ℝ)) : Prop where
  g : K.Core
  ink : Mark.Ink (K.harbor i) β a
  support : Ev (∀ l, a l ≠ 0 → l ∈ duty δ r ∧ l ∈ (K.inlet i).labels)
  links : Ev (∀ t (A : V 3 → Ten ℂ), Quart.RoundSm A →
    (∀ d, rad d = 1 → A d = if 0 < d 2 then a (t, skyDrop d) else 0) →
    Quart.Links D δ (t / δ) (axisFrame K i t) A)
  tame : Control.Tame β bump
  small : ∀ l : Hy Label, Ev (bump l ≠ 0) → Near (𝓝 0) l
  seam :
    let R := hall K i
    Ev (∀ l, a l = bump l • R.recv (domePoint l, tick K i l) (v l))

theorem casting [Tram] [PolarAPI] [Quart.Theory] (g : K.Core) (hv : SeamReady K i v)
    (hδ : Narrow β δ) (hr : Narrow β r) {gain : ℝ} (hg : gain ≤ 0) :
    ∃ D a bump, Device.Design β D gain r ∧ Casting K i β δ r D v a bump := by
  obtain ⟨B, c, he, hc, e⟩ := normalize g hv
  obtain ⟨D, p, heD, hp, hd⟩ := Quart.Theory.design he β hδ.pos hδ.tiny hδ.inv hr.pos hr.tiny hr.inv hg
  let a : Hy SeamAmp := fun l => p l • B l
  let bump : Hy (Label → ℝ) := fun l => p l * c l
  have hs : Ev (∀ l, p l ≠ 0 → l ∈ duty δ r) := hd.mono fun h => h.support
  have hb (l) : TameAt β bump l := tame_cut hδ hr hp hs hc l
  have ha (l : Hy Label) (hl : Ev (a l ≠ 0)) : Ev (l ∈ duty δ r) := by
    filter_upwards [hs, hl] with k h hn using h l fun hz => hn (by simp [a, hz])
  refine ⟨D, a, bump, heD, g, ⟨fun l _ => tame_cut hδ hr hp hs (he.beam.mono fun _ h => h.1) l,
      fun l hl => (g.size_near i l).mpr <| duty_near hδ hr (ha l (hl.mono fun h => h.2))⟩,
    ?_, hd.mono (fun h => h.links), ⟨?_, fun l => (hb l).jet⟩, ?_, ?_⟩
  · refine ev_forall.mpr fun l => ev_imp.mpr fun h =>
      (ha l h).and ((duty_near hδ hr (ha l h)).open (K.inlet i).labels_open (K.inlet i).zero_label)
  · simpa only [contDiff_iff_contDiffAt] using ev_forall.mpr (fun l => (hb l).sm_if trivial)
  · intro l hl
    refine duty_near hδ hr ?_
    filter_upwards [hs, hl] with k h hn using h l fun hz => hn (by simp [bump, hz])
  · exact .of_forall fun l => by dsimp only [a, bump]; rw [e, smul_smul]

variable {D : Hy Device} {a : Hy SeamAmp} {bump : Hy (Label → ℝ)}

namespace Casting

variable (h : Casting K i β δ r D v a bump)
include h

theorem dome_support : Ev (∀ u, rad u.2 = 1 → Mark.extend (K.inlet i) a u ≠ 0 →
    ∃ l ∈ (K.inlet i).labels, l ∈ duty δ r ∧ domePoint l = u) := by
  filter_upwards [h.support] with k h u hu hn
  obtain ⟨_, e, hs⟩ := Mark.mem hu hn
  exact ⟨_, (h _ hs).2, (h _ hs).1, e⟩

theorem links_extend (d : ℝ) :
    Ev (∀ t, |t| < d →
      Quart.Links D δ (t / δ) (axisFrame K i t) (fun x => Mark.extend (K.inlet i) a (t, x))) := by
  have hc : DomeTame β d (Mark.extend (K.inlet i) a) := h.ink.ext_tame (h.g.harbor i) (h.g.spread_lower i _)
  have hs : Ev (∀ u, Dome d u → ContDiffAt ℝ ∞ (Mark.extend (K.inlet i) a) u) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => (hc u hu).sm_if trivial
  filter_upwards [h.links, hs, h.ink.all_labels (h.g.harbor i), h.support] with k hl hs he ha t ht
  refine hl _ _ (fun x hx =>
    (hs (t, x) ⟨ht, hx⟩).comp (f := fun x => (t, x)) x (contDiffAt_const.prodMk contDiffAt_id)) ?_
  intro x hx
  split
  · rename_i hn
    by_cases hz : a (t, skyDrop x) = 0
    · rw [Mark.extend, skyLabel, hz, smul_zero]
    · have e : domePoint (t, skyDrop x) = (t, x) :=
        Chart.domePoint_skyLabel (u := (t, x)) hx hn.le
      rw [← e]
      exact he _ (ha _ hz).2
  · rename_i hn
    rw [Mark.extend, Mark.mask, Real.smoothTransition.zero_of_nonpos
      (show 2 * x 2 ≤ 0 from mul_nonpos_of_nonneg_of_nonpos (by norm_num) (not_lt.mp hn)),
      mul_zero, zero_smul]

omit h in
private theorem song (s : Half) (b : DomeAmp) (u : SkyPt) :
    Musical 1 1 (fun θ => seedScreen s b (u, θ)) :=
  Musical.carrier_packet (k := 1) (n := 1) one_ne_zero (by simp) ((-s.sign) • b u)

theorem screen (s : Half) (d : ℝ) :
    (K.pier i).ScreenOK β d 1 (seedScreen s (Mark.extend (K.inlet i) a)) where
  musical := ⟨1, .of_forall fun _ _ => song s _ _⟩
  tame θ u hu := by
    let L : Ten ℂ →L[ℝ] Ten ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A => carrier 1 ((-s.sign) • A) θ
          map_add' := fun _ _ => by rw [smul_add, carrier_add]
          map_smul' := fun c _ => by rw [smul_comm _ c, carrier_smul]; rfl }
    exact (h.ink.ext_tame (h.g.harbor i) (h.g.spread_lower i _) u hu).map L
  support u hu hn := by
    have hz : Ev (Mark.extend (K.inlet i) a u = 0) := by
      by_contra! he
      exact hn (h.ink.spot (h.g.harbor i) (hu.mono fun u => u.2) (ev_not.mpr he))
    filter_upwards [hz] with k hz θ
    rw [seedScreen, hz, smul_zero, carrier_zero]

omit h in
private theorem music (s : Half) (b : DomeAmp) (z : V 4) :
    Musical 1 1 (fun θ => stream K i s (seedScreen s b) (z, θ)) :=
  Cove.stream_music (song s b _)

omit h in
private theorem pure [PolarAPI] {q : Inlet} (g : q.Core) (hf : q.FluxOK) (s : Half)
    {d : ℝ} (hd : q.c.Range d) (b : DomeAmp)
    (hb : ∀ u, Dome d u → circular (q.c.base (q.c.center u.1)) (q.c.domeCov u) (b u))
    (hs : ∀ u, rad u.2 = 1 → b u ≠ 0 → ∃ l ∈ q.labels, domePoint l = u)
    (z : V 4) (hz : punct d z) :
    circular (q.c.base (q.c.chart z)) (q.c.k s (q.c.chart z))
      (harmon 1 (fun θ => q.c.stream s (seedScreen s b) (z, θ))) := by
  let R := Jetty.room q s d
  have G : R.Valid := ⟨g.toCore, hd.top.le⟩
  obtain ⟨u, r, h, rfl⟩ := G.exists_step hz
  erw [h.stream_harmon (song R.side b u).trig.continuous]
  dsimp only [seedScreen]
  rw [harmon_carrier_self _ _ one_ne_zero]
  by_cases he : b u = 0
  · rw [he, smul_zero, Room.castTT, map_zero, smul_zero]
    exact .zero
  obtain ⟨l, hl, rfl⟩ := hs u h.dome.2 he
  have hc := (hb _ h.dome).real_smul (-R.side.sign)
  let P : Lens := ⟨q, s, d, l, g, hf, hl⟩
  obtain ⟨ha, -, hp, -⟩ := P.transmit h hc.1 hc.1
  exact ⟨ha, hp hc.2⟩

theorem local_seed [PolarAPI] :
    SeedLocal K i β δ r D (Mark.extend (K.inlet i) a) where
  links _ := h.links_extend _
  support _ := by
    filter_upwards [h.dome_support] with k hs u hu hn
    obtain ⟨l, _, hl, rfl⟩ := hs u hu.2 hn
    rwa [Chart.skyLabel_domePoint]
  tame _ := h.ink.ext_tame (h.g.harbor i) (h.g.spread_lower i _)
  screen s {_} _ := h.screen s _
  pure s {d} hd := by
    filter_upwards [h.links_extend d, h.dome_support] with k hl hs z hz
    refine ⟨music .., pure (h.g.inlet i) (h.g.inlet_flux i) s hd _
      (fun u hu => (hl u.1 hu.1).profile.circ u.2 hu.2) ?_ z hz⟩
    intro u hu hn
    obtain ⟨l, hll, _, rfl⟩ := hs u hu hn
    exact ⟨l, hll, rfl⟩

theorem seam_mode [Tram] :
    Ev (∀ l ∈ K.fleet.labels,
      harmon 1 (fun θ => beamHalf K i .back (Mark.extend (K.inlet i) a) (K.seam i .back l, θ)) =
        bump l • v l) := by
  let R := hall K i
  filter_upwards [h.seam, h.ink.all_labels (h.g.harbor i)] with k he hall' l hl
  let b := Mark.extend (K.inlet i) a
  have hl' := (K.inlet_labels i).symm ▸ hl
  have ga := gate h.g hl'
  have hr : R.Step (domePoint l) (tick K i l) := ga.step
  rw [← h.g.inlet_seam hl]
  change harmon 1 (fun θ => R.f.stream R.side (seedScreen R.side b)
      (Jetty.entry (K.inlet i) .back l, θ)) = _
  rw [show _ = R.localPt (domePoint l, tick K i l) from ga.entry_eq,
    hr.stream_harmon (song R.side b _).trig.continuous]
  dsimp only [seedScreen]
  rw [harmon_carrier_self _ _ one_ne_zero, show -R.side.sign = 1 from neg_neg _,
    one_smul, show b _ = _ from hall' l hl', he]
  rw [Room.castTT, ← Complex.coe_smul (bump l), map_smul, Complex.coe_smul, smul_comm,
    ← Room.castTT, hr.castTT_recv]

theorem edge [PolarAPI] [Tram] [Transit] :
    SeedEdge K i β v (fun s => beamHalf K i s (Mark.extend (K.inlet i) a)) bump where
  bump_tame := h.tame
  bump_support := h.small
  seam := h.seam_mode
  reg s {d} hd := by
    obtain ⟨d', hlt, hlt'⟩ := exists_between hd.2
    have hd' : K.Range d' := ⟨hd.1.trans hlt.le, hlt'⟩
    exact WaveAPI.edge h.g hd' hd hlt
      (Transit.homogeneous s (h.g.pier i) hd' (h.screen s d')).regular
  pure s {_} _ := .of_forall fun x _ =>
    music (i := i) s (Mark.extend (K.inlet i) a) (K.fleet.toChart i x)
  equation s {d} hd := by
    have g := h.g
    have hw := Transit.homogeneous s (h.g.pier i) hd (h.screen s d)
    filter_upwards [hw.homogeneous, hw.strong, h.local_seed.pure s hd]
      with k hw hs hp x hx l ha
    have hz := Chart.on_punct g hd hx.1 ha
    have hm := K.fleet.diamond_mono i (Chart.top g hd).le hx.1
    have he := g.phase_germ ha hm
    constructor
    · have hc := (hp _ hz).2
      rw [g.geometry.right_inv hm, ← grad_congr he] at hc
      exact hc
    · intro θ
      constructor
      · have hh := hs _ hz
        dsimp only at hh
        rw [show (K.pier i).c.chart _ = x from g.geometry.right_inv hm] at hh
        rw [jCov, grad_congr he, hess_congr he]
        exact hh θ
      · exact (Chart.waveOp_eq g hd _ hx.1 ha).trans (hw _ hz θ)

end Casting
end Initial

theorem seedAPI [PolarAPI] [Quart.Theory] [Tram] [Passages] [Transit] : SeedAPI where
  seeds g hd hr hg hv := by
    obtain ⟨D, a, b, hD, h⟩ := Initial.casting g hv hd hr hg
    exact ⟨D, _, b, hD, h.local_seed, h.edge⟩
  read_short := by
    intro K i β d g hd ψ hψ
    filter_upwards [Passages.read_short (g.harbor i) hd hψ] with j read w hw l hl hed
    obtain ⟨a, e⟩ := g.inlet_read hl hed
    rw [←e, ←g.inlet_seam hl]
    exact read w hw l ((K.inlet_labels i).symm ▸ hl) a

/-! ## Incoming phase: past-adjustment at the edge -/

theorem phaseAPI [Tram] : PhaseAPI where
  pocket := by
    intro K i β D g hD d hd hlt ψ hψ
    let R : Room := Jetty.room (K.inlet i) .back D
    let H : Hotel := ⟨K.pier i, .back, D, g.pier i, hD⟩
    have G : R.Valid := ⟨g.cove i, (Chart.top g hD).le⟩
    obtain ⟨b, hc, hb⟩ := G.section_radius hlt hD
    let y : Hy (SkyPt → ℝ) := fun u => -ψ (R.localPt (u, b u))
    refine ⟨y, ?_, ?_⟩
    · have ht : Tame β (cap d) (fun u => ψ (R.localPt (u, b u))) :=
        (Interior.of_axis (H.based_axis hψ)).tame_param (isCompact_cap d)
          (p := fun u => R.localPt (u, b u)) (fun u hu => by
            have h := (hb u hu).1
            exact ⟨h.punct, h.localPt_cd.comp (f := fun u => (u, b u)) u
              (contDiffAt_id.prodMk hc.contDiffAt)⟩)
      exact fun u hu => ht.neg _ (hu.mono fun hu => ⟨hu.1.le, hu.2⟩)
    · have hs : Ev (R.Starts ψ) := H.starts hψ
      filter_upwards [hs] with j h P hp hL hf
      obtain ⟨a, e⟩ := h.back_pocket hp hf G rfl hlt hb
      refine ⟨a, e, fun l hl => ?_⟩
      have k := Jetty.gate_ok (g.inlet i) .back hd ((K.inlet_labels i).symm ▸ hl)
      rw [←g.inlet_seam hl]
      have v := e _ k.punct ((k.time rfl).symm ▸ hL)
      rw [← k.onSeam.eq]
      exact eq_neg_of_add_eq_zero_right v

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Polar.Stream.phaseAPI
  Stabilization.Branching.Stab.Laser.Polar.Stream.transit
  Stabilization.Branching.Stab.Laser.Polar.Stream.seedAPI
  Stabilization.Branching.Stab.Laser.Polar.Stream.RayData.ttAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Stream
