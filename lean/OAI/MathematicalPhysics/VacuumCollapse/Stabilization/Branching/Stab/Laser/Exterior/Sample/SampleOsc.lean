module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Sample
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Sample.SampleExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CenteredProfile
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Sample

/-!
# Superpolynomial accuracy of angular averaging at the sensors

A centered oscillatory profile (`Ripple`) is tiny after applying the circuit. We do
parameters by interpolation: only values need cancellation estimates. In particular
the differentiation of a *parameter-dependent* oscillatory integral doesn't have
to thread through the nonstationary phase proof.

This proves the restoration (first two fields of `Wins`). The second part here
returns to zero modulation and does the smooth Taylor expansion giving the last two
fields. `makeAPI` completes the proofs of the sample API.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Branching.Ha SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra SmoothBranching.Stab.Laser.Next Set Filter
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "J" => Jet1 G

variable {s : Scene} {P : ℝ} (a : OK s P)

open MeasureTheory

include a in
lemma OK.slab_interior {x : Sp} {t} (hx : x ∈ slab s t) (hy : x ∈ s.setup.sensors) :
    slab s t ∈ 𝓝 x := by
  obtain ⟨d, dh, hd⟩ := a.shape.timed
  have m := hd.sensors dh a.shape.span_pos (.inl hy)
  rw [slabNo_first a.shape.span_pos hx.1] at m
  have time : first s.setup.span (slabNo s.setup.span t) ∈ 𝓝 (x 0) :=
    Icc_mem_nhds (by linarith [m.1]) (by linarith [m.2])
  have space : cube ∈ 𝓝 (sp x) := by
    apply Metric.closedBall_mem_nhds_of_mem
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_trans ((norm_le_rad _).trans_lt (a.right.supp (.inl hy))) (by norm_num)
  have c : Continuous (sp : Sp → _) := continuous_pi fun i => continuous_apply i.succ
  exact inter_mem ((continuous_apply 0).continuousAt time) (c.continuousAt space)

lemma grad_le (f : Sp → ℝ) (x : Sp) : ‖grad f x‖ ≤ ‖fderiv ℝ f x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  simpa only [grad, pd, Pi.norm_single, norm_one, mul_one] using
    (fderiv ℝ f x).le_opNorm (Pi.single i 1)

/-! ### Oscillation input conditions -/

structure Bell (b : ℝ → Atom) : Prop where
  periodic : Function.Periodic b (2 * π)
  cont : Continuous b
  mean : circleMean b = 0

def ringOut (K : ℝ) (φ : Sp → ℝ) (f : Pad → Atom) (x : Sp) := f (x, K * φ x)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : Scale}
  {U : Hy (Set X)} {f : Hy (X → Pad → Atom)} {φ : Hy (X → Sp → ℝ)}
  {silent : Hy (X → Set Sp)} {w : Hy (ℝ → ℝ)}

structure Rings (Ω : Scale) (w : Hy (ℝ → ℝ)) (f : Hy (X → Pad → Atom))
    (φ : Hy (X → Sp → ℝ)) (silent : Hy (X → Set Sp)) (q : Hy X) (x : Hy Sp) : Prop where
  bell : Ev (Bell (fun θ => f q (x, θ)))
  zero : Ev (x ∈ silent q → ∀ θ, f q (x, θ) = 0)
  grad : Ev (x ∉ silent q) → 1 ≲ ‖grad (φ q) x‖
  jet (θ : Hy ℝ) :
    AllJetAt Ω.sub (w (x 0) * Ω.K) (fun y => f y.1 y.2) (q, x, θ)
  phase : AllJetAt .base 1 (fun y => φ y.1 y.2) (q, x)

structure Ripple (s : Scene) (Ω : Scale) (U : Hy (Set X)) (w : Hy (ℝ → ℝ))
    (f : Hy (X → Pad → Atom)) (φ : Hy (X → Sp → ℝ)) (silent : Hy (X → Set Sp)) : Prop where
  mild : Mild w
  pos (t : Hy ℝ) : Ev (0 < w t)
  opened {q : Hy X} : Ev (q ∈ U) → Ev (IsOpen (silent q))
  here {q : Hy X} {x : Hy Sp} : Ev (q ∈ U) → Ev (x ∈ s.setup.sensors) →
    Rings Ω w f φ silent q x

lemma Rings.crude {q : Hy X} {x : Hy Sp} (h : Rings Ω w f φ silent q x) :
    AllJetAt Ω.poly (w (x 0))
      (fun y => ringOut Ω.K (φ y.1) (f y.1) y.2) (q, x) := by
  have g : AllJetAt Ω.poly 1 (fun y => Ω.K * φ y.1 y.2) (q, x) :=
    ((axB h.phase Ω.poly).const_smul Ω.K_poly.1).mono (by ugrow [])
  refine AllJetAt.comp_centered (f := fun y : X × Sp => (y.1, y.2, Ω.K * φ y.1 y.2)) (x := (q, x))
    (((h.jet _).mono_budget Ω.sub_le).mono (B := w (x 0)) (by ugrow [Ω.K_poly])) ?_
  have e := axCtr (b := Ω.poly) (q := (q, x))
  exact e.fst.prodMk (e.snd.prodMk (g.sub (.const g.val)))

namespace Channel

variable (c : Channel s)

def box (t : ℝ) (S : Set Sp) : Set Sp :=
  (slab s t ∩ tsupport c.recv) \ S

def listen (t : ℝ) (f : Pad → Atom) (x : Sp) (θ : ℝ) :=
  (slab s t).indicator (fun y => c.recv y (f (y, θ))) x

lemma box_compact {t S} (h : IsOpen S) : IsCompact (c.box t S) :=
  ((slab_compact s t).inter_right (isClosed_tsupport _)).diff h

lemma senses {t S x} (h : x ∈ c.box t S) : x ∈ s.setup.sensors := c.sens ⟨h.1.2, h.1.1.2⟩

lemma hear_cont (x) : ContinuousAt c.recv x :=
  (ev_const.mp (axCd (c.hear x))).continuousAt

lemma readListen {t K : ℝ} {φ : Sp → ℝ} {f : Pad → Atom}
    (h : Seen s (ringOut K φ f)) :
    c.read (ringOut K φ f) t = ∫ x, c.listen t f x (K * φ x) := by
  have g : ContinuousOn (c.input (ringOut K φ f)) (slab s t) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    by_cases hy : x ∈ tsupport c.recv
    · exact (c.hear_cont x).clm_apply (h _ (c.sens ⟨hy, hx.2⟩))
    · refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with y e
      rw [input, e]; rfl
  rw [c.as_integral g, ← integral_indicator (slab_compact s t).measurableSet]
  rfl

lemma centered {t : ℝ} {S : Set Sp} {f : Pad → Atom}
    (h : ∀ x ∈ s.setup.sensors, Bell (fun θ => f (x, θ)) ∧ (x ∈ S → ∀ θ, f (x, θ) = 0)) :
    CenteredProfile (c.box t S) (c.listen t f) := by
  have off x (hx : x ∉ c.box t S) (θ : ℝ) : c.listen t f x θ = 0 := by
    unfold listen
    by_cases hy : x ∈ slab s t
    swap; · exact indicator_of_notMem hy _
    rw [indicator_of_mem hy]
    by_cases hz : x ∈ tsupport c.recv
    · rw [(h x (c.sens ⟨hz, hy.2⟩)).2 (by by_contra hn; exact hx ⟨⟨hy, hz⟩, hn⟩), map_zero]
    · rw [(notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds]; rfl
  refine ⟨fun x θ => ?_, fun x => ?_, off⟩
  · by_cases hx : x ∈ c.box t S
    · simp only [listen, indicator_of_mem hx.1.1, (h x (c.senses hx)).1.periodic θ]
    · rw [off x hx, off x hx]
  · by_cases hx : x ∈ c.box t S
    · have b := (h x (c.senses hx)).1
      rw [circleMean_congr (show ∀ θ, c.listen t f x θ = c.recv x (f (x, θ))
          from fun _ => indicator_of_mem hx.1.1 _), circleMean_clm _ b.cont, b.mean, map_zero]
    · rw [circleMean_congr (off x hx), circleMean_zero]

end Channel

namespace Ripple

variable (h : Ripple s Ω U w f φ silent) {q : Hy X}
include h

lemma seen (hq : Ev (q ∈ U)) : Ev (Seen s (ringOut Ω.K (φ q) (f q))) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
    (axCd (axSlice (g := fun v => ringOut Ω.K (φ v) (f v)) (h.here hq hx).crude)).mono fun hi => hi.continuousAt

variable (c : Channel s) (hq : Ev (q ∈ U)) (t : Hy ℝ)
include a hq

lemma crude : AllJetAt Ω.poly (w t) (fun v => c.read (ringOut Ω.K (φ v) (f v)) t) q :=
  c.read_jet t fun _ hx hy =>
    (h.here hq hy).crude.mono (by ugrow [h.mild (a.close hx)])

lemma listen_jet {x : Hy Sp} (hx : Ev (x ∈ c.box t (silent q))) (θ : Hy ℝ) :
    AllJetAt Ω.sub (w t * Ω.K) (Function.uncurry (c.listen t (f q))) (x, θ) := by
  have k : Ev (x ∈ slab s t) := hx.mono fun hi => hi.1.1
  have g : Ev (x ∈ s.setup.sensors) := hx.mono fun hi => c.senses hi
  have j := (axL (axB (c.hear x) Ω.sub) θ).clm_apply (axSlice ((h.here hq g).jet θ))
  refine (j.mono (by ugrow [h.mild (a.close k)])).congr ?_
  filter_upwards [k, g] with i hi gi
  filter_upwards [continuousAt_fst (a.slab_interior hi gi)] with z hz
  change z.1 ∈ slab s t at hz
  simp only [Function.uncurry, Channel.listen, indicator_of_mem hz]

lemma tiny : ‖c.read (ringOut Ω.K (φ q) (f q)) t‖ ≺[Ω.poly] w t := by
  let S : Hy (Set Sp) := c.box t (silent q)
  have center : Ev (CenteredProfile S (c.listen t (f q))) := by
    have e : Ev (∀ x ∈ s.setup.sensors, Bell (fun θ => f q (x, θ)) ∧
        (x ∈ silent q → ∀ θ, f q (x, θ) = 0)) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun hx => (h.here hq hx).bell.and (h.here hq hx).zero
    exact e.mono fun hi => c.centered hi
  have vol : volume.real S ≲ 1 := by
    have v : Ev (0 ≤ volume.real S ∧ volume.real S ≤ volume.real (slab s t)) :=
      .of_forall ⟨measureReal_nonneg, measureReal_mono (fun _ hx => hx.1.1)
        (slab_compact s t).measure_ne_top⟩
    ugrow [v, slab_bound s t]
  rw [Ω.negl_iff]
  intro n
  have main := CenteredProfile.nonstationary_grad (φ := φ q) (μ := volume) Ω.K (n+2)
    ((h.opened hq).mono fun hi => c.box_compact hi) center
    (fun x hx θ => h.listen_jet a c hq t hx θ _)
    (fun x hx => by
      have b := h.here hq (hx.mono fun hi => c.senses hi)
      refine ⟨axB (axSlice b.phase) Ω.sub _, ?_⟩
      have m : Ev (0 ≤ ‖grad (φ q) x‖ ∧ ‖grad (φ q) x‖ ≤ ‖fderiv ℝ (φ q) x‖) :=
        .of_forall ⟨norm_nonneg _, grad_le _ _⟩
      ugrow [m, b.grad (hx.mono fun hi => hi.2)])
  have eqn : Ev (c.read (ringOut Ω.K (φ q) (f q)) t =
      ∫ x, c.listen t (f q) x (Ω.K * φ q x)) :=
    (h.seen hq).mono fun hi => c.readListen hi
  simp only [← abs_pow, pow_add] at main
  ugrow [eqn, main, vol, h.pos t, Ω.K_sub]

end Ripple

variable {radius : ℝ}
local notation "U₀" => (Metric.ball (0 : X) radius)

include a in
lemma Ripple.decay (h : Ripple s Ω U₀ w f φ silent) (n : ℕ) :
    Bounded U₀ .base (fun t => (Ω.K ^ n)⁻¹ * w t)
      (fun q => respond s (ringOut Ω.K (φ q) (f q))) := by
  refine a.bounded_of_read fun c q hq t j => ⟨(h.crude a c hq t j).cd, ?_⟩
  have hp : 0 < radius := Metric.pos_of_mem_ball hq.exists_point.choose_spec
  have cone : InterpCone Ω.poly (fun y => Ev (y ∈ U₀)) q 1 :=
    (InterpCone.of_ball hq).scale (by ugrow [hp])
  have l := cone.jnorm_little (k := (j+1 : ℕ)) (.const _)
    (fun _ hz => (h.tiny a c hz t).little)
    (fun _ hz => h.crude a c hz t _) (j := j) (.of_forall j.lt_succ_self)
  ugrow [l, Ω.Kpow_poly n]

/-- Saturation puts all superpolynomial estimates under one envelope. -/
lemma saturate (Ω : Scale) {g : Hy (X → Panel)} (hw : ∀ t : Hy ℝ, Ev (0 < w t))
    (h : ∀ n : ℕ, Bounded U .base (fun t => (Ω.K ^ n)⁻¹ * w t) g) :
    ∃ η : Hy ℝ, η ≺[Ω.poly] 1 ∧ Bounded U .base (fun t => η * w t) g := by
  obtain ⟨n, hn, e⟩ := overspill (fun n => ∀ q ∈ U, ∀ x : Sp,
      jnorm n (fun y => g y.1 y.2) (q, x) ≤ (Ω.K ^ n)⁻¹ * w (x 0))
    (fun n => ev_forall.mpr fun q => ev_imp.mpr fun hq => ev_forall.mpr fun x => by
      have b := (h (n+1) q hq x n).bound
      simp only [pow_succ] at b
      have p : Ev (0 < Ω.K ^ n) := Ω.K_pos.mono fun hi => pow_pos hi _
      ugrow [b, Ω.K_sub, p, hw (x 0)])
  refine ⟨(Ω.K ^ n)⁻¹, Ω.negl_iff.mpr (fun j => ?_), fun q hq x j => ⟨(h 0 q hq x j).cd, ?_⟩⟩
  · have g : Ev (1 < Ω.K) := by ugrow [Ω.K_pos, Ω.K_sub]
    filter_upwards [g, hn.ev (eventually_gt_atTop j)] with i hi gi
    rw [abs_of_pos (inv_pos.mpr (pow_pos (by linarith) _)), abs_one, ← div_eq_mul_inv,
      div_lt_one (pow_pos (by linarith) _)]
    exact pow_lt_pow_right₀ hi gi
  · rw [Budget.bound_base]
    apply Bound.of_le (.of_forall (jnorm_nonneg ..))
    filter_upwards [hq, e, hn.ev (eventually_ge_atTop j)] with i hi ei gi
    exact (jnorm_mono gi).trans (ei q hi x)

lemma Bounded.congr_ball {g g' : Hy (X → Panel)} {b}
    (h : Bounded U₀ b w g)
    (e : ∀ q : Hy X, Ev (q ∈ U₀) → Ev (g' q = g q)) :
    Bounded U₀ b w g' := by
  have k : Ev (∀ q ∈ U₀, g' q = g q) := ev_forall.mpr fun q => ev_imp.mpr (e q)
  intro q hq x
  refine (h q hq x).congr ?_
  filter_upwards [k, hq] with i hi gi
  filter_upwards [continuousAt_fst (Metric.isOpen_ball.mem_nhds gi)] with y hy
  rw [hi y.1 hy]

include a in
lemma Ripple.result (h : Ripple s Ω U₀ w f φ silent) {g : Hy (X → Panel)}
    (e : ∀ q : Hy X, Ev (q ∈ U₀) → Ev (g q = respond s (ringOut Ω.K (φ q) (f q)))) :
    ∃ η : Hy ℝ, η ≺[Ω.poly] 1 ∧ Bounded U₀ .base (fun t => η * w t) g :=
  saturate Ω h.pos fun n => (h.decay a n).congr_ball e

/-! ### The actual ripple -/

section
variable (s) (K : ℝ) (r d : Rep)

def signal (z : Pad) : Atom :=
  ((mod1 K⁻¹ r z).1, constraint s K⁻¹ r z)

def changeSignal (z : Pad) : Atom :=
  ((dmod1 K⁻¹ r d z).1, dconstraint s K⁻¹ r d z)

def dsignal (z : Pad) : Atom :=
  changeSignal s K r d z + (K * d.φ z.1) • dTheta (signal s K r) z

def osc (z : Pad) : Atom := signal s K r z - report s K⁻¹ r z.1

def dosc (z : Pad) : Atom := dsignal s K r d z - dreport s K⁻¹ r d z.1

end

section
variable {K : ℝ} {r d : Rep} {x : Sp}

lemma Bell.center {f : ℝ → Atom} (hp : Function.Periodic f (2 * π))
    (hc : Continuous f) {v} (hv : circleMean f = v) :
    Bell (fun t => f t - v) :=
  ⟨fun θ => by rw [hp], hc.sub continuous_const,
    by rw [circleMean_sub hc continuous_const, circleMean_const, hv, sub_self]⟩

lemma mean_pair {g : G} {w : Vec ℝ} {f : ℝ → Atom}
    (hc : Continuous f) (hl : circleMean (fun t => (f t).1) = g)
    (hr : circleMean (fun t => (f t).2) = w) : circleMean f = (g, w) :=
  Prod.ext ((circleMean_clm (ContinuousLinearMap.fst ℝ _ _) hc).symm.trans hl)
    ((circleMean_clm (ContinuousLinearMap.snd ℝ _ _) hc).symm.trans hr)

structure Tune (r : Rep) (x : Sp) : Prop where
  round : RoundAt x r
  mean : hoop r.amp x = 0

lemma Rounds.tune (h : Rounds s r) (hx : x ∈ s.setup.sensors) : Tune r x := ⟨h.1 _ hx, h.2 _ hx⟩

lemma Tune.per (h : Tune r x) : Function.Periodic (fun θ => signal s K r (x, θ)) (2*π) := by
  intro θ
  exact Prod.ext (by simp only [signal, mod1, h.round.self_of_nhds θ]) (h.round.con θ)

lemma Tune.val (h : Tune r x) (i : At r x) :
    circleMean (fun θ => r.g x + K⁻¹ • r.amp (x, θ)) = r.g x := by
  have c := continuous_slice (fun θ => (i.amp θ).of_le (by decide))
  have g : Continuous (fun θ => K⁻¹ • r.amp (x, θ)) := c.const_smul K⁻¹
  rw [circleMean_add continuous_const g, circleMean_const,
    circleMean_smul, ← hoop, h.mean, smul_zero, add_zero]

namespace OK

variable (h : Ready K⁻¹ r x)
include a h

lemma signal_cd (θ) : ContDiffAt ℝ 1 (signal s K r) (x, θ) :=
  (h.cd_mod θ).fst.prodMk (a.constraint_cd h θ)

lemma osc_bell (hr : Tune r x) : Bell (fun θ => osc s K r (x, θ)) := by
  have c := continuous_slice (a.signal_cd h)
  exact .center hr.per c (mean_pair c (hr.val h.toAt) rfl)

lemma dosc_bell (hr : Tune r x) (j : At d x) (hd : Tune d x) :
    Bell (fun θ => dosc s K r d (x, θ)) := by
  let f θ := signal s K r (x, θ)
  let g θ := dTheta (signal s K r) (x, θ)
  have pf : Function.Periodic f (2*π) := hr.per
  have deriv (θ) : HasDerivAt f (g θ) θ := hasDerivAt_theta
    (a.signal_cd h θ).differentiableAt_one
  have pg : Function.Periodic g (2*π) := by
    intro θ
    have hh : HasDerivAt (fun t => f (t + 2*π)) (g (θ + 2*π)) θ :=
      by simpa only [one_smul] using! (deriv (θ + 2*π)).scomp θ ((hasDerivAt_id' θ).add_const _)
    rw [funext pf] at hh
    exact hh.unique (deriv θ)
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun θ =>
    (((a.signal_cd h θ).continuousAt_fderiv (by decide)).clm_apply continuousAt_const).comp
      (continuousAt_const.prodMk continuousAt_id)
  have c := continuous_slice (f := changeSignal s K r d) fun θ =>
    (h.cd_dmod j θ).fst.prodMk (a.dconstraint_cd h j θ)
  have cs : Continuous (fun θ => (K * d.φ x) • g θ) := cg.const_smul (K * d.φ x)
  refine Bell.center (f := fun θ => changeSignal s K r d (x, θ) + (K * d.φ x) • g θ)
    (v := dreport s K⁻¹ r d x) (fun θ => ?_) (c.add cs) ?_
  · have p : changeSignal s K r d (x, θ + 2 * π) = changeSignal s K r d (x, θ) :=
      Prod.ext (by simp only [changeSignal, dmod1, hd.round.self_of_nhds θ])
        (hr.round.dcon hd.round θ)
    simp only [p, pg θ]
  · rw [circleMean_add c cs, circleMean_smul,
      circleMean_zero_of_hasDerivAt pf cg deriv, smul_zero, add_zero]
    exact mean_pair c (hd.val j) rfl

end OK

lemma quiet_open (r : Rep) : IsOpen {x | QuietAt r x} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx

lemma QuietAt.sig (h : QuietAt r x) (θ) : signal s K r (x, θ) = raw s r.g x := by
  rw [signal, constraint, h.mod]; rfl

lemma QuietAt.osc_zero (h : QuietAt r x) (θ) : osc s K r (x, θ) = 0 := by
  simp only [osc, h.sig, h.quiet, sub_self]

include a in
lemma OK.quiet_dosc (h : Ready K⁻¹ r x) (i : QuietAt r x) (j : QuietAt d x) (θ) :
    dosc s K r d (x, θ) = 0 := by
  have e := (hasDerivAt_theta (a.signal_cd h θ).differentiableAt_one).deriv
  simp only [dosc, dsignal, ← e, i.sig, deriv_const, smul_zero, add_zero, i.dquiet j,
    changeSignal, dconstraint, i.dmod j, i.mod]
  exact sub_self _

lemma eval_formula (r : Rep) (K : ℝ) :
    r.eval K = fun y => r.g y + K⁻¹ • r.amp (y, K * r.φ y) := by
  funext y; simp [Rep.eval, angle]

variable (k : K ≠ 0)

include k in
lemma At.eval_mod (h : At r x) :
    j1 (r.eval K) x = mod1 K⁻¹ r (x, K * r.φ x) := by
  let z : Pad := (x, K * r.φ x)
  have ha := ((h.amp z.2).differentiableAt (by decide)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk
      (((h.φ.differentiableAt (by decide)).hasFDerivAt).const_smul K))
  have hb := ((h.g.differentiableAt (by decide)).hasFDerivAt).add (ha.const_smul K⁻¹)
  rw [eval_formula]
  refine Prod.ext rfl (funext fun i => ?_)
  let v : Sp := Pi.single i 1
  refine (DFunLike.congr_fun hb.fderiv v).trans ?_
  change pd i r.g x + K⁻¹ • (fderiv ℝ r.amp z) (v, K * pd i r.φ x) =
    pd i r.g x + K⁻¹ • dSpace i r.amp z + pd i r.φ x • dTheta r.amp z
  rw [show (v, K * pd i r.φ x) = (v, (0 : ℝ)) + (K * pd i r.φ x) • ((0 : Sp), (1 : ℝ))
        from Prod.ext (by simp) (by simp),
    map_add, map_smul, smul_add, smul_smul, inv_mul_cancel_left₀ k, ← add_assoc]
  rfl

include k in
lemma At.raw_eval (h : At r x) : raw s (r.eval K) x = signal s K r (x, K * r.φ x) := by
  rw [raw, h.eval_mod k, eval_formula]; rfl

lemma Tick.move {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Pad → E} {w} {θ : ℝ → ℝ} {v : ℝ} (h : Tick (x, θ 0) f w)
    (hv : HasDerivAt θ v 0) :
    HasDerivAt (fun t => f t (x, θ t)) (w + v • dTheta (f 0) (x, θ 0)) 0 := by
  let L := fderiv ℝ (Function.uncurry f) (0, x, θ 0)
  have d := h.1.differentiableAt_one.hasFDerivAt
  have m : w = L (1, 0) := h.2.unique
    (d.comp_hasDerivAt (f := fun t => (t, x, θ 0)) (f' := (1, 0)) 0
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ _)))
  have g : dTheta (f 0) (x, θ 0) = L (0, 0, 1) :=
    DFunLike.congr_fun (d.comp _ ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv (0, 1)
  rw [m, g, ← map_smul, ← map_add,
    show ((1 : ℝ), (0 : Pad)) + v • ((0 : ℝ), (0 : Sp), (1 : ℝ)) = (1, 0, v)
      from Prod.ext (by simp) (Prod.ext (by simp) (by simp))]
  exact d.comp_hasDerivAt (f := fun t => (t, x, θ t)) (f' := (1, 0, v)) 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) x).prodMk hv))

include k in
lemma Dot.eval {b : ℝ → Rep}
    (g : Dot x (fun t => (b t).g) d.g)
    (f : Dot x (fun t => (b t).φ) d.φ)
    (e : Dot (x, K * (b 0).φ x) (fun t => (b t).amp) d.amp) :
    Dot x (fun t => (b t).eval K) (deval K (b 0) d) := by
  simp only [eval_formula]
  let θ t y := K * (b t).φ y
  have c : ContDiffAt ℝ 2 (fun z : ℝ × Sp => (z.1, z.2, θ z.1 z.2)) (0, x) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (f.1.const_smul K))
  refine ⟨g.1.add ((e.1.comp (0, x) c).const_smul K⁻¹), ?_⟩
  have m := c.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [g.2, f.2, m.snd.eventually e.2,
    m.eventually (e.tick.1.eventually (by decide))] with y gy fy ey dy
  have hy : Tick (y, θ 0 y) (fun t => (b t).amp) (d.amp (y, θ 0 y)) := ⟨dy, ey⟩
  have a' := (hy.move (θ := fun t => θ t y) (fy.const_smul K)).const_smul K⁻¹
  rw [smul_add, smul_smul, smul_eq_mul K, inv_mul_cancel_left₀ k] at a'
  exact gy.add a'

include k a in
lemma OK.draw_eval (h : Ready K⁻¹ r x) (j : At d x) :
    draw s (r.eval K) (deval K r d) x = dsignal s K r d (x, K * r.φ x) := by
  let b := line r d
  have be : b 0 = r := line_zero
  rw [← be]
  let θ t := K * (b t).φ x
  have g : Dot x (fun t => (b t).g) d.g := .line h.g j.g
  have f : Dot x (fun t => (b t).φ) d.φ := .line h.φ j.φ
  have e : Dot (x, θ 0) (fun t => (b t).amp) d.amp := .line (h.amp _) (j.amp _)
  have hd := (g.eval k f e).raw (s := s) (by rw [be, eval_formula]; exact h.good _)
  have eqn (t) : raw s ((b t).eval K) x = signal s K (b t) (x, θ t) :=
    (h.line j t).raw_eval k
  rw [funext eqn] at hd
  have m := tick_mod (p := K⁻¹) g f e
  have c := a.tick_constraint (p := K⁻¹) g f e (by rw [be]; exact h.good _)
  have v : Tick (x, θ 0) (fun t => signal s K (b t)) (changeSignal s K (b 0) d (x, θ 0)) :=
    ⟨m.1.fst.prodMk c.1, m.2.fst.prodMk c.2⟩
  exact hd.unique (v.move (θ := θ) (f.tick.2.const_smul K))

lemma j1_germ {u v : TenField} (e : u =ᶠ[𝓝 x] v) : j1 u x = j1 v x :=
  Prod.ext e.eq_of_nhds (funext fun _ => DFunLike.congr_fun e.fderiv_eq _)

include k in
lemma At.raw_here (h : At r x) {u} (e : u =ᶠ[𝓝 x] r.eval K) :
    raw s u x = report s K⁻¹ r x + ringOut K r.φ (osc s K r) x := by
  rw [ringOut, osc, add_sub_cancel, ← h.raw_eval k, raw, e.eq_of_nhds, j1_germ e]; rfl

include k a in
lemma OK.draw_here (h : Ready K⁻¹ r x) (j : At d x) {u v} (e : u =ᶠ[𝓝 x] r.eval K)
    (f : v =ᶠ[𝓝 x] deval K r d) :
    draw s u v x = dreport s K⁻¹ r d x + ringOut K r.φ (dosc s K r d) x := by
  rw [ringOut, dosc, add_sub_cancel, ← a.draw_eval k h j,
    draw, f.eq_of_nhds, j1_germ e, j1_germ f]; rfl

end

lemma Near.seen {b} {f : Hy (X → Sp → Atom)} {q : Hy X}
    (h : Near s U b w f) (hq : Ev (q ∈ U)) : Ev (Seen s (f q)) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    (axCd (axSlice (h q hq x hx))).mono fun hi => hi.continuousAt

variable {r d : Hy (X → Rep)} {b : Budget} {A : Hy ℝ} {z : Hy ℂ} {u v : Hy (X → TenField)}

namespace Shot

variable (h : Shot s Ω U r u)
include a h

lemma ripple :
    Ripple s Ω U (fun _ => 1) (fun q => osc s Ω.K (r q)) (fun q => (r q).φ)
      (fun q => {x | QuietAt (r q) x}) := by
  refine ⟨mild_const, fun _ => .of_forall zero_lt_one, fun _ => .of_forall (quiet_open _), ?_⟩
  intro q x hq hx
  have b := h.valid hq hx
  refine ⟨?_, .of_forall (fun hi => QuietAt.osc_zero hi), ?_, fun θ => ?_, b.φ⟩
  · filter_upwards [b.ready, h.rounds, hq, hx] with i bi hi qi xi
    exact a.osc_bell bi ((hi _ qi).tune xi)
  · intro hn
    exact (h.nonstat q hq x hx).resolve_left (ev_not.mp hn)
  · have j := ((b.mod θ).fst.prodMk (a.con b θ)).sub (axPad (a.report_bound b) θ)
    exact (axB j Ω.sub).mono (by ugrow [Ω.K_sub])

lemma restore_eq (q : Hy X) (hq : Ev (q ∈ U)) :
    Ev (actual s (u q) - env s Ω.K⁻¹ (r q) =
      respond s (ringOut Ω.K (r q).φ (osc s Ω.K (r q)))) := by
  have i : Near s U .base (fun _ => 1) (fun y => report s Ω.K⁻¹ (r y)) :=
    fun _ hy _ hx => a.report_bound (r := r) (p := fun _ => Ω.K⁻¹) (h.valid hy hx)
  have e : Ev (EqOn (raw s (u q))
      (report s Ω.K⁻¹ (r q) + ringOut Ω.K (r q).φ (osc s Ω.K (r q))) s.setup.sensors) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    filter_upwards [(h.valid hq hx).ready, Ω.K_pos, h.eval, hq, hx] with i bi ki hi qi xi
    exact bi.raw_here ki.ne' (hi _ qi x xi)
  filter_upwards [e, i.seen hq, (h.ripple a).seen hq] with n en hn gn
  rw [a.actual_eq, a.env_eq, a.congr en, a.add hn gn]; abel

variable (j : DShot s P Ω U r b A z d v) (hb : b ≤ Ω.sub) (hp : Ev (0 < A))
include j hb hp

lemma dripple :
    Ripple s Ω U (fun t => A * fare P z t) (fun q => dosc s Ω.K (r q) (d q))
      (fun q => (r q).φ) (fun q => {x | QuietAt (r q) x ∧ QuietAt (d q) x}) := by
  refine ⟨mild_fare j.cost, fun _ => hp.mono fun hi => mul_pos hi (fare_pos ..),
    fun _ => .of_forall ((quiet_open _).inter (quiet_open _)), ?_⟩
  intro q x hq hx
  have i := h.valid hq hx
  have k := j.field hq hx
  refine ⟨?_, i.ready.mono (fun bi hi => a.quiet_dosc bi hi.1 hi.2), ?_, fun θ => ?_, i.φ⟩
  · filter_upwards [i.ready, k.ordinary, h.rounds, j.rounds, hq, hx] with n bi ki hi ji qi xi
    exact a.dosc_bell bi ((hi _ qi).tune xi) ki ((ji _ qi).tune xi)
  · intro hn
    rcases h.nonstat q hq x hx with e|e
    · exact (j.nonstat q hq x hx).resolve_left fun f => ev_not.mp hn (e.and f)
    · exact e
  · have g : AllJetAt .base 1 (fun y => signal s Ω.K (r y.1) y.2) (q, x, θ) :=
      (i.mod θ).fst.prodMk (a.con i θ)
    have e := ((i.dmod k θ).fst.prodMk (a.dcon i k θ)).mono_budget hb
    have f := axMs (((axPad k.φ θ).mono_budget hb).const_smul (.refl Ω.K))
      (axB (axDiff (g := fun q => signal s Ω.K (r q)) g (0, 1)) Ω.sub)
    exact ((e.mono (by ugrow [Ω.K_sub])).add (f.mono (by ugrow []))).sub
      (((axPad (a.dreport_bound i k) θ).mono_budget hb).mono (by ugrow [Ω.K_sub]))

lemma drestore_eq (q : Hy X) (hq : Ev (q ∈ U)) :
    Ev (dactual s (u q) (v q) - denv s Ω.K⁻¹ (r q) (d q) =
      respond s (ringOut Ω.K (r q).φ (dosc s Ω.K (r q) (d q)))) := by
  have i : Near s U b (fun t => A * fare P z t) (fun y => dreport s Ω.K⁻¹ (r y) (d y)) :=
    fun _ hy _ hx => a.dreport_bound (r := r) (p := fun _ => Ω.K⁻¹) (d := d)
      (h.valid hy hx) (j.field hy hx)
  have e : Ev (EqOn (draw s (u q) (v q))
      (dreport s Ω.K⁻¹ (r q) (d q) + ringOut Ω.K (r q).φ (dosc s Ω.K (r q) (d q)))
      s.setup.sensors) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    filter_upwards [(h.valid hq hx).ready, (j.field hq hx).ordinary, Ω.K_pos, h.eval, j.eval,
      hq, hx] with n bi di ki hi ji qi xi
    exact a.draw_here ki.ne' bi di (hi _ qi x xi) (ji _ qi x xi)
  filter_upwards [e, i.seen hq, (h.dripple a j hb hp).seen hq] with n en hn gn
  rw [dactual_eq, denv_eq, a.congr en, a.add hn gn, add_sub_cancel_left]

end Shot

include a in
theorem Shot.restore (h : Shot s Ω U₀ r u) :
    ∃ η : Hy ℝ, η ≺[Ω.poly] 1 ∧ Bounded U₀ .base (fun _ => η)
      (fun q => actual s (u q) - env s Ω.K⁻¹ (r q)) := by
  simpa only [mul_one] using (h.ripple a).result a (h.restore_eq a)

include a in
theorem Shot.drestore (h : Shot s Ω U₀ r u) (j : DShot s P Ω U₀ r b A z d v)
    (hb : b ≤ Ω.sub) (hp : Ev (0 < A)) :
    ∃ η : Hy ℝ, η ≺[Ω.poly] A ∧ Bounded U₀ .base (fun t => η * fare P z t)
      (fun q => dactual s (u q) (v q) - denv s Ω.K⁻¹ (r q) (d q)) := by
  obtain ⟨η, hη, e⟩ := (h.dripple a j hb hp).result a
    (g := fun q => dactual s (u q) (v q) - denv s Ω.K⁻¹ (r q) (d q)) (h.drestore_eq a j hb hp)
  refine ⟨η * A, by ugrow [hp, hη], ?_⟩
  simpa only [mul_assoc] using e

/-! ## First-order expansion

Return first to zero modulation at fixed amplitude (the `K⁻¹` cost is lower
order). Exact zero-modulation averaging puts us back in ordinary readings. Then
expand to first order *before* reading; all Taylor-error estimates are at the sensor,
on slow functions.
-/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {q : Hy X} {x : Hy Sp} {δ ε : Hy ℝ}

lemma small_wave (Ω : Scale) : Ω.K⁻¹ ≺ 1 := by ugrow [Ω.K_sub]
lemma small_sigma (Ω : Scale) : Ω.σ ≺ 1 := by ugrow [Ω.a_sub, Ω.σ_sub]
lemma lower_wave (Ω : Scale) : Ω.K⁻¹ ≺ Ω.σ := by ugrow [Ω.a_pow, Ω.a_sub, Ω.a_pos, Ω.σ_sub]

omit [NormedSpace ℝ E] in
lemma axClose {a b : Hy E} {u : E} (h : Ultra.Near (𝓝 u) a) (g : ‖a - b‖ ≺ 1) :
    Ultra.Near (𝓝 u) b := by
  rw [near_nhds_iff] at *
  have e : Ev (0 ≤ dist b u ∧ dist b u ≤ ‖a - b‖ + dist a u) :=
    .of_forall ⟨dist_nonneg, by rw [← dist_eq_norm, dist_comm a b]; exact dist_triangle ..⟩
  ugrow [e, g, h]

lemma Safe.shift {a b : Hy G} (h : Safe a) (g : ‖a - b‖ ≺ 1) : Safe b := by
  obtain ⟨_, t, e⟩ := h
  exact ⟨_, t, axClose e g⟩

local notation "jk" => AllJetAt Budget.base
local notation "ValidΩ" => Valid (fun _ => Ω.K⁻¹)

lemma Valid.base (h : ValidΩ r q x) : Safe ((r q).g x) := by
  apply (h.safe 0).shift
  simp only [add_sub_cancel_left, norm_smul]
  ugrow [small_wave Ω, (h.amp 0).val]

lemma Valid.along (h : ValidΩ r q x) {p : Hy ℝ}
    (g : Ev (p ∈ segment ℝ Ω.K⁻¹ 0)) :
    p ≺ 1 ∧ ∀ θ : Hy ℝ, Safe ((r q).g x + p • (r q).amp (x, θ)) := by
  have t := near_zero_iff.mpr (small_wave Ω)
  have e := near_zero_iff.mp (t.of_segment (near_zero_iff.mpr (by ugrow [])) g)
  refine ⟨e, fun θ => h.base.shift ?_⟩
  simp only [sub_add_cancel_left, norm_neg, norm_smul]
  ugrow [e, (h.amp θ).val]

lemma Valid.zero (h : ValidΩ r q x) : Valid (fun _ => 0) r q x :=
  ⟨h.toFieldAt, .zero, (h.along (.of_forall (right_mem_segment ..))).2⟩

lemma axExtra {f : Hy (X × E → F)} {y : Hy E} (h : jk A f (q, y)) (p : Hy ℝ) :
    jk A (fun z => f (z.1.1, z.2)) ((q, p), y) := by
  have t : jk 1 (fun z => z - ((q, p), y)) ((q, p), y) := axCtr
  exact .comp_centered (x := ((q, p), y)) (f := fun z : (X × ℝ) × E => (z.1.1, z.2)) h (t.fst.fst.prodMk t.snd)

lemma FieldAt.extra (h : FieldAt .base A d q x) (p : Hy ℝ) :
    FieldAt .base A (fun z => d z.1) (q, p) x :=
  ⟨axExtra h.g p, axExtra h.φ p, fun θ => axExtra (h.amp θ) p⟩

lemma Valid.extra (h : ValidΩ r q x) {p : Hy ℝ} (g : Ev (p ∈ segment ℝ Ω.K⁻¹ 0)) :
    Valid Prod.snd (fun z => r z.1) (q, p) x :=
  ⟨h.toFieldAt.extra p, axR (.id (by ugrow [(h.along g).1])) q, (h.along g).2⟩

lemma axWave (K : Hy ℝ) (f : Hy ((X × ℝ) × Sp → Atom))
    (h : ∀ p : Hy ℝ, Ev (p ∈ segment ℝ K 0) → jk A f ((q, p), x)) :
    jk (K * A) (fun y => f ((y.1, K), y.2) - f ((y.1, 0), y.2)) (q, x) := by
  have t : jk 1 (fun y => y - (q, x)) (q, x) := axCtr
  refine (AllJetAt.comp_sub_centered (h := f) (x := (q, x))
    (f := fun y : X × Sp => ((y.1, K), y.2)) (g := fun y : X × Sp => ((y.1, 0), y.2))
    (A := K) (B := A) ?_
    ((t.fst.prodMk (.const (c := K - K) (by simp; ugrow []))).prodMk t.snd)
    ((t.fst.prodMk (.const (c := (0 : ℝ) - 0) (by simp; ugrow []))).prodMk t.snd)
    ?_).mono (by ugrow [])
  · simp only [Prod.mk_sub_mk, sub_self, sub_zero]
    exact (.prodMk (.prodMk .zero (.const (by ugrow []))) .zero)
  · intro z hz
    have e : Ev (z.1.2 ∈ segment ℝ K 0 ∧ z = ((q, z.1.2), x)) := hz.mono (by
      intro i hi
      obtain ⟨a, b, ha, hb, hab, k⟩ := hi
      rw [← k]
      refine ⟨⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
      simp [← add_smul, hab])
    exact (h _ e.left).congr_point (e.right.mono fun hi => hi.symm)

include a in
lemma OK.waveDiff (h : ValidΩ r q x) :
    jk Ω.K⁻¹ (fun y => report s Ω.K⁻¹ (r y.1) y.2 - report s 0 (r y.1) y.2) (q, x) :=
  (axWave Ω.K⁻¹ (fun z => report s z.1.2 (r z.1.1) z.2)
    (fun _ g => a.report_bound (h.extra g))).mono (by ugrow [])

include a in
lemma OK.dwaveDiff (h : ValidΩ r q x) (j : FieldAt .base A d q x) :
    jk (Ω.K⁻¹ * A)
      (fun y => dreport s Ω.K⁻¹ (r y.1) (d y.1) y.2 - dreport s 0 (r y.1) (d y.1) y.2) (q, x) :=
  axWave Ω.K⁻¹ _ fun p g => a.dreport_bound (h.extra g) (j.extra p)

/-! ### Taylor at one sensor -/

lemma axAction {m n : Hy (X → E →L[ℝ] F)} {u v : Hy (X → E)}
    (hm : jk 1 m q) (hd : jk Ω.σ (fun y => m y - n y) q) (hv : jk A v q)
    (h : jk (δ * A) (fun y => u y - Ω.σ • v y) q)
    (g : δ ≲ ε) (g' : Ω.σ * Ω.σ ≲ ε) :
    jk (ε * A) (fun y => m y (u y) - Ω.σ • n y (v y)) q := by
  have l : jk (ε * A) (fun y => m y (u y - Ω.σ • v y)) q :=
    (hm.clm_apply h).mono (by ugrow [g])
  refine (l.add (((hd.clm_apply hv).const_smul (.refl Ω.σ)).mono (by ugrow [g']))).congr ?_
  exact .of_forall (.of_forall fun y => by
    simp only [map_sub, map_smul, sub_apply, smul_sub]; abel)

section
variable {Q₁ Q₀ u v : Hy (X → E)} {φ : E → F} [CompleteSpace F]
  (h₁ : jk 1 Q₁ q) (h₀ : jk 1 Q₀ q)
  (step : jk Ω.σ (fun y => Q₁ y - Q₀ y) q)
  (g : ∃ z, ContDiffAt ℝ ∞ φ z ∧ Ultra.Near (𝓝 z) (Q₁ q) ∧ Ultra.Near (𝓝 z) (Q₀ q))
include h₁ h₀ step g

lemma axTangent (jc : jk A v q) (j : jk (δ * A) (fun y => u y - Ω.σ • v y) q)
    (k : δ ≲ ε) (k' : Ω.σ * Ω.σ ≲ ε) :
    jk (ε * A) (fun y => fderiv ℝ φ (Q₁ y) (u y) - Ω.σ • fderiv ℝ φ (Q₀ y) (v y)) q := by
  obtain ⟨z, t, l, m⟩ := g
  have t' : ContDiffAt ℝ ∞ (fderiv ℝ φ) z := t.fderiv_right (by simp)
  exact axAction (h₁.comp_left (.of_near t' l))
    (step.comp_sub_of_near h₁ h₀ t' l m) jc j k k'

lemma axSecant (jc : jk 1 v q)
    (j : jk δ (fun y => Q₁ y - Q₀ y - Ω.σ • v y) q)
    (k : δ ≲ ε) (k' : Ω.σ * Ω.σ ≲ ε) :
    jk ε (fun y => φ (Q₁ y) - φ (Q₀ y) - Ω.σ • fderiv ℝ φ (Q₀ y) (v y)) q := by
  obtain ⟨z, t, l, m⟩ := g
  have lm : Ultra.Near (𝓝 (z, z)) (Q₁ q, Q₀ q) := l.tendsto.prodMk_nhds m.tendsto
  have t' : ContDiffAt ℝ ∞ (chord φ) (z, z) :=
    contDiffAt_chord (by simpa using t) (by decide)
  have b := h₁.prodMk h₀
  have d : jk Ω.σ (fun y => (Q₁ y, Q₀ y) - (Q₀ y, Q₀ y)) q := by
    simp only [Prod.mk_sub_mk, sub_self]; exact step.prodMk .zero
  have e := d.comp_sub_of_near b (h₀.prodMk h₀) t' lm (m.tendsto.prodMk_nhds m.tendsto)
  simp only [chord_diag] at e
  have j' := axAction (u := fun y => Q₁ y - Q₀ y) (b.comp_left (.of_near t' lm)) e
    jc (j.mono (by ugrow [])) k k'
  simp only [mul_one] at j'
  refine j'.congr ?_
  have near := eventually_chord_apply_sub (x := z) (y := z) (f := φ)
    (by simpa using t.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp))
  filter_upwards [lm.ev (eventually_eventually_nhds.mpr near), axCd b] with i hi gi
  filter_upwards [gi.continuousAt.eventually hi] with y hy
  simp only [hy]

end

lemma axJ {f : Hy (X → TenField)} (h : jk A (fun y => f y.1 y.2) (q, x)) :
    jk A (fun y => j1 (f y.1) y.2) (q, x) :=
  h.prodMk (.pi fun _ => axDiff h _)

lemma axLin_eq {f g : Hy (X → TenField)} {B : Hy ℝ}
    (hf : jk A (fun y => f y.1 y.2) (q, x))
    (hg : jk B (fun y => g y.1 y.2) (q, x)) (r : Hy ℝ) :
    Ev ((fun y : X × Sp => j1 (f y.1) y.2 - r • j1 (g y.1) y.2) =ᶠ[𝓝 (q, x)]
        fun y => j1 (f y.1 - r • g y.1) y.2) := by
  filter_upwards [axCd hf, axCd hg] with i hi gi
  filter_upwards [hi.eventually (by decide), gi.eventually (by decide)] with y hy gy
  refine Prod.ext rfl (funext fun j => ?_)
  exact (DFunLike.congr_fun
    (((hy.comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt_one.hasFDerivAt).sub
      (((gy.comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt_one.hasFDerivAt).const_smul r)).fderiv
    _).symm

lemma axSub_eq {f g : Hy (X → TenField)}
    (hf : jk 1 (fun y => f y.1 y.2) (q, x)) (hg : jk 1 (fun y => g y.1 y.2) (q, x)) :
    Ev ((fun y : X × Sp => j1 (f y.1) y.2 - j1 (g y.1) y.2) =ᶠ[𝓝 (q, x)]
        fun y => j1 (f y.1 - g y.1) y.2) := by simpa only [one_smul] using axLin_eq hf hg 1

def query (s : Scene) (g : X → TenField) (y : X × Sp) : Data :=
  (s.envBase.uncurry y.2, j1 (g y.1) y.2)

def deltaQ (v : X → TenField) (y : X × Sp) : Data := (0, j1 (v y.1) y.2)

lemma axDelta (h : jk A (fun y => v y.1 y.2) (q, x)) : jk A (deltaQ v) (q, x) :=
  .prodMk .zero (axJ h)

structure Draft (Ω : Scale) (r : Hy (X → Rep)) (baseField : Hy (X → TenField)) (q : Hy X) (x : Hy Sp)
    : Prop extends Valid (fun _ => Ω.K⁻¹) r q x where
  slow : jk 1 (fun y => baseField y.1 y.2) (q, x)
  gap : jk Ω.σ (fun y => (r y.1).g y.2 - baseField y.1 y.2) (q, x)

variable {g c : Hy (X → TenField)}

namespace Draft

variable (h : Draft Ω r g q x)
include h
local notation "Q₁" => query s (fun y => Rep.g (r y))
local notation "Q₀" => query s g

lemma step : jk Ω.σ (fun y => Q₁ y - Q₀ y) (q, x) := by
  simp only [query, Prod.mk_sub_mk, sub_self]
  exact .prodMk .zero ((axJ (f := fun y => (r y).g - g y) h.gap).congr
    (axSub_eq (f := fun y => (r y).g) h.g h.slow))

include a

lemma q₁ : jk 1 Q₁ (q, x) :=
  a.setting.prodMk (axJ (f := fun y => (r y).g) h.g)

lemma q₀ : jk 1 Q₀ (q, x) := a.setting.prodMk (axJ h.slow)

lemma common : ∃ z : Data, ContDiffAt ℝ ∞ Reduced.C z ∧
    Ultra.Near (𝓝 z) (Q₁ (q, x)) ∧ Ultra.Near (𝓝 z) (Q₀ (q, x)) := by
  obtain ⟨z, hz, m⟩ := h.base.addr (z := Q₁ (q, x)) (Budget.bound_base.mp (h.q₁ a).val)
  exact ⟨z, C_cd hz, m, axClose m (by ugrow [small_sigma Ω, (h.step (s := s)).val])⟩

lemma raw₀ : jk 1 (fun y => raw s (g y.1) y.2) (q, x) := by
  obtain ⟨_, t, _, m⟩ := h.common a
  exact h.slow.prodMk ((h.q₀ a).comp_left (.of_near t m))

lemma draw₀ (j : jk A (fun y => c y.1 y.2) (q, x)) :
    jk A (fun y => draw s (g y.1) (c y.1) y.2) (q, x) := by
  obtain ⟨_, t, _, m⟩ := h.common a
  exact j.prodMk ((((h.q₀ a).comp_left (.of_near (t.fderiv_right (by simp)) m)).clm_apply
    (axDelta j)).mono (by ugrow []))

lemma tangent
    (ju : jk A (fun y => u y.1 y.2) (q, x)) (jv : jk A (fun y => v y.1 y.2) (q, x))
    (j : jk (δ * A) (fun y => u y.1 y.2 - Ω.σ • v y.1 y.2) (q, x))
    (k : δ ≲ ε) (k' : Ω.σ * Ω.σ ≲ ε) :
    jk (ε * A)
      (fun y => draw s (r y.1).g (u y.1) y.2 - Ω.σ • draw s (g y.1) (v y.1) y.2)
      (q, x) := by
  have e : jk (δ * A) (fun y => deltaQ u y - Ω.σ • deltaQ v y) (q, x) := by
    simp only [deltaQ, Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_self]
    exact .prodMk .zero ((axJ (f := fun y => u y - Ω.σ • v y) j).congr
      (axLin_eq ju jv Ω.σ))
  exact (j.mono (by ugrow [k])).prodMk
    (axTangent (h.q₁ a) (h.q₀ a) h.step (h.common a) (axDelta jv) e k k')

omit a in
lemma gap2 (jc : jk 1 (fun y => c y.1 y.2) (q, x))
    (j : jk δ (fun y => (r y.1).g y.2 - g y.1 y.2 - Ω.σ • c y.1 y.2) (q, x)) :
    jk δ (fun y => Q₁ y - Q₀ y - Ω.σ • deltaQ c y) (q, x) := by
  simp only [deltaQ, query, Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_self]
  refine .prodMk .zero ((axJ (f := fun y => (r y).g - g y - Ω.σ • c y) j).congr ?_)
  filter_upwards [axSub_eq (f := fun y => (r y).g) h.g h.slow,
    axLin_eq (f := fun y => (r y).g - g y) h.gap jc Ω.σ] with i hi li
  exact (hi.sub (.refl _ _)).trans li

lemma secant (jc : jk 1 (fun y => c y.1 y.2) (q, x))
    (j : jk δ (fun y => (r y.1).g y.2 - g y.1 y.2 - Ω.σ • c y.1 y.2) (q, x))
    (k : δ ≲ ε) (k' : Ω.σ * Ω.σ ≲ ε) :
    jk ε
      (fun y => raw s (r y.1).g y.2 - raw s (g y.1) y.2 - Ω.σ • draw s (g y.1) (c y.1) y.2)
      (q, x) := by
  exact (j.mono (by ugrow [k])).prodMk
    (axSecant (h.q₁ a) (h.q₀ a) h.step (h.common a) (axDelta jc) (h.gap2 jc j) k k')

end Draft

/-! ### Putting it all together -/

namespace Shot

variable (h : Shot s Ω (Metric.ball (0 : X) radius) r u)

include h

lemma draft (f : First s Ω U₀ r g c) (hq : Ev (q ∈ U₀)) (hx : Ev (x ∈ s.setup.sensors)) :
    Draft Ω r g q x := by
  obtain ⟨δ, e, i⟩ := f.leads
  refine ⟨h.valid hq hx, f.base q hq x hx, ?_⟩
  have j := ((i q hq x hx).mono (B := Ω.σ) (by ugrow [e])).add
    (((f.column q hq x hx).const_smul (.refl Ω.σ)).mono (by simp only [Pi.one_apply]; ugrow []))
  simpa only [Pi.sub_apply, Pi.smul_apply, sub_add_cancel] using j

lemma zero_report (hq : Ev (q ∈ U₀)) (hx : Ev (x ∈ s.setup.sensors)) (a : OK s P) :
    Ev (report s 0 (r q) x = raw s (r q).g x) := by
  filter_upwards [(h.valid hq hx).zero.ready, h.rounds, hq, hx] with i hi gi qi xi
  exact a.report_zero hi ((gi q qi).1 x xi)

lemma zero_dreport (j : DShot s P Ω U₀ r .base 1 z d v)
    (hq : Ev (q ∈ U₀)) (hx : Ev (x ∈ s.setup.sensors)) (a : OK s P) :
    Ev (dreport s 0 (r q) (d q) x = draw s (r q).g (d q).g x) := by
  filter_upwards [(h.valid hq hx).zero.ready, (j.field hq hx).ordinary,
    h.rounds, j.rounds, hq, hx] with i hi ji gi ki qi xi
  exact a.dreport_zero hi ((gi q qi).1 x xi) ji ((ki q qi).1 x xi)

include a

lemma seen_raw (f : First s Ω U₀ r g c) (hq : Ev (q ∈ U₀)) :
    Ev (Seen s (raw s (g q))) :=
  Near.seen (f := fun q => raw s (g q))
    (b := .base) (w := fun _ => 1) (fun _ hy _ hx => (h.draft f hy hx).raw₀ a) hq

lemma seen_draw (f : First s Ω U₀ r g c) (m : Near s U₀ .base w v)
    (hq : Ev (q ∈ U₀)) : Ev (Seen s (draw s (g q) (v q))) :=
  Near.seen (f := fun q => draw s (g q) (v q)) (w := w) (b := .base)
    (fun y hy x hx => (h.draft f hy hx).draw₀ a (m y hy x hx)) hq

end Shot

lemma Seen.sub {f g} (h : Seen s f) (j : Seen s g) : Seen s (f - g) :=
  fun _ hx => (h _ hx).sub (j _ hx)

lemma mergeCosts (Ω : Scale) {η : Hy ℝ}
    (h : η ≺[Ω.poly] 1) (g : δ ≺ Ω.σ) :
    ∃ ε : Hy ℝ, ε ≺ Ω.σ ∧ η ≲ ε ∧ δ ≲ ε ∧ Ω.σ * Ω.σ ≲ ε ∧ Ω.K⁻¹ ≲ ε := by
  have step {a b : Hy ℝ} (ha : a ≺ Ω.σ) (hb : b ≺ Ω.σ) :
      ∃ c : Hy ℝ, c ≺ Ω.σ ∧ a ≲ c ∧ b ≲ c :=
    (bound_total a b).elim (fun t => ⟨_, hb, t, .refl _⟩) fun t => ⟨_, ha, .refl _, t⟩
  obtain ⟨_, h₁, i, j⟩ := step (show η ≺ Ω.σ by ugrow [h, Ω.σ_poly]) g
  obtain ⟨_, h₂, k, l⟩ := step (show Ω.σ * Ω.σ ≺ Ω.σ by ugrow [small_sigma Ω, g]) (lower_wave Ω)
  obtain ⟨_, m, e, f⟩ := step h₁ h₂
  exact ⟨_, m, i.trans e, j.trans e, k.trans f, l.trans f⟩

lemma Bounded.add_small {v : Hy (ℝ → ℝ)} {f g : Hy (X → Panel)}
    (h : Bounded U .base v f) (i : Bounded U .base w g)
    (j : ∀ t : Hy ℝ, v t ≲ w t) :
    Bounded U .base w (fun q => f q + g q) :=
  fun q hq x => ((h q hq x).mono (by ugrow [j (x 0)])).add (i q hq x)

namespace Shot

variable (h : Shot s Ω (Metric.ball (0 : X) radius) r u)
include a h

theorem first (f : First s Ω U₀ r g c) :
    ∃ ε : Hy ℝ, ε ≺ Ω.σ ∧ Bounded U₀ .base (fun _ => ε)
      (fun q => actual s (u q) - actual s (g q) - Ω.σ • dactual s (g q) (c q)) := by
  obtain ⟨η, i, e⟩ := h.restore a
  obtain ⟨δ, j, m⟩ := f.leads
  obtain ⟨ε, hi, bη, bδ, bσ, bk⟩ := mergeCosts Ω i j
  let err : Hy (X → Sp → Atom) := fun q =>
    (report s Ω.K⁻¹ (r q) - report s 0 (r q)) +
    (raw s (r q).g - raw s (g q) - Ω.σ • draw s (g q) (c q))
  have l : Near s U₀ .base (fun _ => ε) err :=
    fun q hq x hx => ((a.waveDiff (h.valid hq hx)).mono (by ugrow [bk])).add
      ((h.draft f hq hx).secant a (f.column q hq x hx) (m q hq x hx) bδ bσ)
  refine ⟨_, hi, (e.add_small (a.bound mild_const l) (fun _ => bη)).congr_ball fun q hq => ?_⟩
  have n : Near s U₀ .base (fun _ => 1) (fun y => report s Ω.K⁻¹ (r y)) :=
    fun _ hy _ hx => a.report_bound (r := r) (p := fun _ => Ω.K⁻¹) (h.valid hy hx)
  have k : Ev (EqOn (err q)
      (report s Ω.K⁻¹ (r q) - raw s (g q) - Ω.σ • draw s (g q) (c q)) s.setup.sensors) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    filter_upwards [h.zero_report hq hx a] with i hi
    simp only [err, Pi.add_apply, Pi.sub_apply, hi]
    abel
  filter_upwards [k, n.seen hq, h.seen_raw a f hq, h.seen_draw a f f.column hq] with i ki ni gi ci
  rw [a.congr ki, a.sub (ni.sub gi) (ci.smul _), a.sub ni gi, respond_smul,
    a.actual_eq (u := g q), dactual_eq, a.env_eq]
  abel

theorem dfirst (f : First s Ω U₀ r g c) (p : DShot s P Ω U₀ r .base 1 z d v)
    {w : Hy (X → TenField)} (t : DFirst s P Ω U₀ z d w) :
    ∃ ε : Hy ℝ, ε ≺ Ω.σ ∧ Bounded U₀ .base (fun y => ε * fare P z y)
      (fun q => dactual s (u q) (v q) - Ω.σ • dactual s (g q) (w q)) := by
  obtain ⟨η, i, e⟩ := h.drestore a p (Budget.base_le _) (.of_forall zero_lt_one)
  obtain ⟨δ, j, m⟩ := t.leads
  obtain ⟨ε, hi, bη, bδ, bσ, bk⟩ := mergeCosts Ω i j
  let err : Hy (X → Sp → Atom) := fun q =>
    (dreport s Ω.K⁻¹ (r q) (d q) - dreport s 0 (r q) (d q)) +
    (draw s (r q).g (d q).g - Ω.σ • draw s (g q) (w q))
  have l : Near s U₀ .base (fun y => ε * fare P z y) err := by
    intro q hq x hx
    have fld := p.field hq hx
    simp only [one_mul] at fld
    exact ((a.dwaveDiff (h.valid hq hx) fld).mono (by ugrow [bk])).add
      ((h.draft f hq hx).tangent a (u := fun y => (d y).g) fld.g (t.column q hq x hx)
        (m q hq x hx) bδ bσ)
  refine ⟨_, hi, (e.add_small (a.bound (mild_fare p.cost) l)
    (fun _ => bη.mul (.refl _))).congr_ball fun q hq => ?_⟩
  have n : Near s U₀ .base (fun y => 1 * fare P z y)
      (fun y => dreport s Ω.K⁻¹ (r y) (d y)) :=
    fun _ hy _ hx => a.dreport_bound (r := r) (p := fun _ => Ω.K⁻¹) (d := d)
      (h.valid hy hx) (p.field hy hx)
  have k : Ev (EqOn (err q)
      (dreport s Ω.K⁻¹ (r q) (d q) - Ω.σ • draw s (g q) (w q)) s.setup.sensors) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    filter_upwards [h.zero_dreport p hq hx a] with i hi
    simp only [err, Pi.add_apply, Pi.sub_apply, hi]
    abel
  filter_upwards [k, n.seen hq, h.seen_draw a f t.column hq] with i ki ni wi
  rw [a.congr ki, a.sub ni (wi.smul _), respond_smul, dactual_eq (u := g q), denv_eq]
  abel

theorem wins : Wins s P Ω U₀ r u where
  restore := h.restore a
  drestore := h.drestore a
  first := h.first a
  dfirst i j k := h.dfirst a i j k

end Shot

public theorem makeAPI : API where
  exact := OK.exact
  super a := a.super
  wins a h := h.wins a

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Sample.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Sample
