module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Cross.Gluing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FourthProjection
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Slab
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadSpectrum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthAffine

/-!
# Lifted plane waves for a shutter crossing

We apply `Slab.solve` to the pre wave and to lifts with prescribed
localized plane trace. Also construct a periodic extension through part
of the entry buffer, and analyze its spectrum.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Cross

set_option autoImplicit false

open scoped Dominance Price VDom

open Filter Topology Torus
open scoped Accelerate

/-! ## Pre pulse -/

namespace Base

variable (d : Base)

/-- Geometric-optics pulse as delivered by `solve`. Amplitude at most
source or data price `a` plus `10N`. Support radius `R`. -/
structure Pulse (a : ℝ) (R : ℋ ℝ) where
  φ : ℋ (X 4 → ℝ)
  v : ℋ d.k.Field
  phase (y : ℋ (X 4)) (hy : Ev (y ∈ d.s.box)) : Phase d.s d.P.a φ y
  amp (y : ℋ (X 4)) (hy : Ev (y ∈ d.s.box)) :
    Local d.s (size d.s (d.s.K.val ^ a)) R v y

lemma cap {b} (hS : d.s.K.Bd b d.s.S) (i) :
    d.s.K.g.Dom (d.s.cap 8 i) (d.s.K.val ^ b) := by
  cases i using Fin.cases with
  | zero => exact hS.dom
  | succ i =>
    change d.s.K.g.Dom (d.s.R^8) _
    dominance only [hS, d.s.huge]

/-- Cuff radius for the entry plane split. -/
abbrev launch : ℋ ℝ := 2*d.s.r ^ 108

/-- Cuff radius for the exit plane split (leaving room up to `reach`
for propagation). -/
abbrev land : ℋ ℝ := d.reach/4

/-- Suitable cutoff radius. -/
def Span (R : ℋ ℝ) : Prop :=
  Ev (d.s.r ^ 120 ≤ R ∧ 4*R ≤ d.reach)

lemma launch_span : d.Span d.launch := by
  unfold Span launch reach
  vdom +npow [d.s.pos_r, d.s.r_small]

lemma land_span : d.Span d.land := by
  unfold Span land reach
  vdom +npow [d.s.pos_r, d.s.r_small]

variable {d} {R : ℋ ℝ}

lemma Span.pos (hr : d.Span R) : Ev (0 < R) := by
  evt [d.s.pos_r, hr] with hp hr
  exact (pow_pos hp _).trans_le hr.1

lemma Span.mag (hr : d.Span R) : d.s.K.Mag 0 R := by
  unfold Span reach at hr
  vdom +npow [d.s.r_mag, d.s.pos_r, hr]

namespace Pulse

variable {a : ℝ} (u : d.Pulse a R) {y : ℋ (X 4)}

def wave : ℋ d.k.Field := osc d.s.M u.φ u.v
def cov (y : ℋ (X 4)) : ℋ (X 4) := d.s.M • grad u.φ y

lemma supp (hy : Ev (y ∈ d.s.box)) :
    Ev (u.wave y ≠ 0 → ‖X.tail y‖ ≤ R) := by
  evt [(u.amp y hy).supp] with h
  contrapose!; intro he
  rw [wave, osc, h he, smul_zero]

private lemma wander (hy : Ev (y ∈ d.s.box)) {b} (hS : d.s.K.Bd b d.s.S) :
    d.s.K.Wander b (d.m - b) (fun x => d.s.M * u.φ x) y := by
  have h := u.phase y hy
  have h' : d.s.K.Wander b (-b) u.φ y := by
    refine Gauge.Drift.kof_pd (UCAt.of_ev h.sm) fun i => ?_
    rw [neg_add_cancel]
    unfold Scale.Sym
    simp only [Real.rpow_zero]
    exact (h.high.cost fun j => (d.s.cap_up (by decide) j).trans (d.cap hS j)).apply i
  exact h'.ksmul d.ok.freq.1

lemma amp_tame (hy : Ev (y ∈ d.s.box)) {b} (hS : d.s.K.Bd b d.s.S) :
    d.s.K.Tame y b (a + 10*d.N) u.v := by
  have h := u.amp y hy
  refine ⟨h.sm, (h.high.cost (d.cap hS)).mono ?_⟩
  unfold size N
  vdom +npow [d.ok.freq, d.ok.fast]

lemma tame (hy : Ev (y ∈ d.s.box)) :
    d.s.K.Tame y d.p (a + 10*d.N) u.wave := by
  have hs : d.s.K.Bd d.p d.s.S :=
    d.ok.fast.mono (by unfold p; price only [d.mpos, d.Bpos])
  have he := Scale.Tame.cis ((u.phase y hy).sm.mono fun h => (CAt.const d.s.M).mul h)
    ((u.wander hy hs).kmono (by unfold p; price only [d.Bpos]))
  exact (he.smul (u.amp_tame hy hs)).mono (zero_add _).le

lemma deliver {F : ℋ d.k.Field}
    (hn : (View.of d.s.K d.s.box).Null (d.P.act u.wave - F))
    {x : ℋ (X 4)} (hx : Ev (x ∈ d.s.box)) (he : Ev (d.Q x = d.P x))
    (hr : Ev (R ≤ d.reach)) (hearly : Ev (x 0 ≤ -0.31 → u.v x = 0)) :
    d.At (a + 10*d.N) F u.wave x := by
  refine ⟨u.tame hx, ?_, fun b => ((hn.bd b).of_val x hx).congr ?_⟩
  · evt [u.supp hx, hr, hearly] with hs hr hearly
    refine fun h => ⟨lt_of_not_ge fun h' => h ?_, (hs h).trans hr⟩
    rw [wave, osc, hearly h', smul_zero]
  · evt [he]; rw [Pair.act_at he, Pi.sub_apply]

end Pulse

variable (d)

abbrev forcing : ℋ d.k.Field := osc d.s.M d.φ d.f

lemma zero_local (w width : ℋ ℝ) (y : ℋ (X 4)) :
    Local (ι := d.k.Idx) d.s w width 0 y :=
  ⟨Ev.all (CAt.const _), Ev.all (fun _ => rfl), Gauge.Sym.zero⟩

/-- The pre pulse: zero trace far to the left, forced. -/
lemma pre :
    ∃ u : d.Pulse d.i d.launch, ∀ x : ℋ (X 4), Ev (x ∈ d.s.box) → Ev (d.Q x = d.P x) →
      d.At (d.i + 10*d.N) d.forcing u.wave x := by
  obtain ⟨v, hv, -, hl, he⟩ :=
    solve d.s d.P d.φ (-0.31) (d.s.K.val ^ d.i) (d.s.r^108) 0 d.f True
      (fun y hy => d.ok.host y (d.big hy)) d.ok.phase (Ev.all (by norm_num))
      ⟨d.i, by vdom⟩ (by vdom +npow [d.s.r_small, d.s.pos_r])
      (fun y _ => d.zero_local _ _ y) d.ok.local_rhs
      (fun _ => d.ok.early.mono fun h y hy => ⟨fun _ => rfl, h y hy⟩)
  let u : d.Pulse d.i d.launch := ⟨_, v, fun y hy => d.ok.phase y (d.med hy), hv⟩
  refine ⟨u, fun x hx hc => u.deliver he hx hc ?_ ?_⟩
  · unfold launch reach
    vdom +npow [d.s.r_small, d.s.pos_r]
  · evt [hx, hl trivial] with hx hl; exact hl x hx

end Base

/-! ## Lifting a section plane -/

namespace Stage
open StableAttractors.Extensions
open scoped EvRW

variable (d : Stage)

lemma clear {x : ℋ (X 4)} (hx : Ev (x ∈ d.s.box)) (ht : Ev (d.σ < |x 0|)) :
    Ev (d.Q x = d.P x) := by
  evt [hx, ht, d.gate.clear] with hx ht hc
  exact hc x hx ht

lemma entry_seam : d.Seam d.entry := by
  unfold Seam entry; vdom [d.width]

lemma exit_seam : d.Seam d.exit := by
  unfold Seam exit; vdom [d.width]

private lemma nonzero : Ev (d.s.M ≠ 0) := by vdom [d.ok.freq]

private def tilt (p : ℋ (X 3)) : ℋ (X 4) :=
  X.cons 0 (d.s.M⁻¹ • p)

private lemma pd_dot {n : ℕ} (v : X n) (i : Fin n) :
    pd i (dotCLM _ v) = fun _ => v i := by
  funext x
  rw [pd_of i (dotCLM _ v).hasFDerivAt, dotCLM_apply,
    axis_pi, dotProduct_single, mul_one]

private lemma seed {p : ℋ (X 3)} (hp : d.Dir p) (y : ℋ (X 4)) :
    Seed d.s (dotCLM _ (d.tilt p)) y := by
  have g (v : X 4) : grad (dotCLM _ v) = fun _ => v := by funext x i; exact congrFun (pd_dot v i) x
  refine ⟨⟨Ev.all (dotCLM _ (d.tilt p)).contDiff.contDiffAt, ?_, fun i => ?_, ?_,
    fun i j => ?_⟩, ?_⟩ <;> simp only [g, pds_cons, pds_nil, pd_dot, pd_const]
  · change ¬ ordinary.Dom (1 : ℋ ℝ) (d.s.M⁻¹ * p 0 - 1)
    have e : Ev (d.s.M⁻¹ * p 0 - 1 = d.s.M⁻¹ * (p 0 - d.s.M)) :=
      d.nonzero.mono fun h => by rw [mul_sub, inv_mul_cancel₀ h]
    evrw [e]
    dominance only [hp.tau]
  · change ordinary.Dom (d.s.M⁻¹ * X.tail p i) d.s.β
    dominance only [hp.eta.coord i]
  · exact .zero
  · exact .zero
  · refine .const ?_
    have h : d.s.K.Bd 0 (d.s.M⁻¹ • p) := by dominance only [hp.size, d.ok.freq]
    simpa only [Real.rpow_zero] using! (Scale.Bd.zero.cons h).dom

lemma cuff_tame {R : ℋ ℝ} (hr : d.Span R) (y : ℋ (X 4)) : d.s.K.Tame y 0 0 (cuff R) :=
  fog_tame hr.pos (by rw [neg_zero]; exact hr.mag) _ _

private lemma cuff_local {R : ℋ ℝ} (hr : d.Span R)
    {j} {c : ℋ (d.I → ℂ)} (hc : d.s.K.Bd j c) (y : ℋ (X 4)) :
    Local d.s (d.s.K.val ^ j) (2*R) (fun x => cuff R x • c) y := by
  have ht := ((d.cuff_tame hr y).smul (.const hc)).mono (zero_add _).le
  refine ⟨ht.smooth, ?_, ht.sym.cost ?_⟩
  · evt [hr.pos] with hp
    intro h
    rw [(cuff_out hp h.le).self_of_nhds, zero_smul]
  · intro i
    cases i using Fin.cases <;> simp only [Scales.cap, X.cons_zero, X.cons_succ] <;>
      dominance only [d.s.huge]

private lemma tangential {x : X 4} {f g : X 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : ∀ᶠ y in 𝓝 x, y 0 = x 0 → f y = g y) :
    pd 1 f x = pd 1 g x := by
  let v := axis (X 4) 1
  refine (hf.along_line v).unique ((hg.along_line v).congr_of_eventuallyEq ?_)
  have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    simpa using (hasDerivAt_affine x v 0).continuousAt.tendsto
  exact (ht.eventually h).mono fun s hs => hs (by simp [v, axis_pi])

/-- Lifted plane on section `z`. We charge the same price increase as
in pre. Spatial focus needed for axial transmission: the specific
carrier `p 0` (in addition to common direction estimates). -/
structure Port (a : ℝ) (z R : ℋ ℝ) where
  u : d.Pulse a (2*(2*R))
  p : ℋ (X 3)
  dir : d.Dir p
  focus (x : ℋ (X 4)) (hx : Ev (x ∈ d.s.box)) (he : Ev (x 0 = z)) :
    Ev (u.cov x 1 = p 0)
  beam (x : ℋ (X 4)) (hx : Ev (x ∈ d.s.box)) (ht : Ev (-0.31 < x 0 ∧ d.σ < |x 0|)) :
    d.At (a + 10*d.N) 0 u.wave x

/-- Lift a spatial plane trace to a solve (in clear portions). -/
lemma lift_plane {z R : ℋ ℝ} (hz : d.Seam z) (hr : d.Span R)
    {a} {p : ℋ (X 3)} {c : ℋ (d.I → ℂ)} (hp : d.Dir p) (hc : d.s.K.Bd a c) :
    ∃ t : d.Port a z R, d.Match z t.u.wave (plane R p c) := by
  have hz' : Ev (|z| ≤ 0.35) := by unfold Seam at hz; vdom [hz, d.narrow_width]
  obtain ⟨φ, hφ, tr, -⟩ :=
    extend d.s d.P.a z (dotCLM _ (d.tilt p)) False
      (fun y hy => (d.ok.host y hy).toPrincipal) hz'
      (fun y _ => d.seed hp y) False.elim
  obtain ⟨v, hv, vtr, -, hn⟩ :=
    solve d.s d.P φ z (d.s.K.val ^ a) (2*R) (fun x => cuff R x • c) 0 False
      (fun y hy => d.ok.host y (d.big hy)) hφ hz' ⟨a, by vdom⟩
      (by evt [hr, hr.pos] with hr h; unfold Base.reach at hr; price only [hr.1, hr.2, h])
      (fun y _ => d.cuff_local hr hc y) (fun y _ => d.zero_local _ _ y) False.elim
  let u : d.Pulse a (2*(2*R)) := ⟨φ, v, fun y hy => hφ y (d.med hy), hv⟩
  refine ⟨⟨u, p, hp, ?_, ?_⟩, ?_⟩
  · intro x hx he
    evt [d.med hx, he, tr, (u.phase x hx).sm, d.nonzero] with hx he tr sm hm
    change d.s.M * pd 1 u.φ x = _
    rw [tangential (g := dotCLM _ (d.tilt p)) (sm.diff le_top)
      (dotCLM _ _).differentiableAt, pd_dot]
    · exact mul_inv_cancel_left₀ hm _
    · filter_upwards [d.s.open_med.mem_nhds hx] with y hy
      exact fun h => tr y hy (h.trans he)
  · intro x hx ht
    refine u.deliver ?_ hx (d.clear hx (ht.mono And.right)) ?_ ?_
    · have e [Cur] : osc d.s.M φ (0 : Field d.k.Idx) = 0 := funext fun _ => smul_zero _
      simpa only [e] using! hn
    · evt [hr]; price only [hr.2]
    · exact ht.mono fun ht h => False.elim (ht.1.not_ge h)
  · intro x hx he
    refine Scale.Negl.zero.congr ?_
    evt [hx, he, tr, vtr, d.nonzero] with hx he tr vtr hm
    have e : d.s.M * φ x = p ⬝ᵥ X.tail x := by
      rw [tr x (d.s.box_subset_med hx) he, dotCLM_apply, X.dot_tail,
        tilt, X.cons_zero, zero_mul, zero_add, X.tail_cons,
        smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ hm]
    change 0 = osc d.s.M φ v x - _
    rw [osc, e, vtr x hx he, plane, smul_comm]
    exact (sub_self _).symm

/-- For an exit trace, solve the homogeneous problem to its right. -/
lemma emit {a} {g : ℋ d.k.Field} (hg : d.Trace d.exit a g) :
    d.Tail d.exit (a + 10*d.N + 6*d.N) (fun x => cuff d.land x • g x) := by
  refine superpose hg d.land_span.pos fun p c hp hc => ?_
  obtain ⟨t, ht⟩ := d.lift_plane d.exit_seam d.land_span hp hc
  refine ⟨_, fun x hx hh => t.beam x hx ?_, ht⟩
  unfold exit at hh
  vdom! [d.width, hh]

/-! ## Inner geometry -/

/-- Resolution of frequency analysis for axial injection. -/
abbrev q := 0.7*d.m

/-- In the window (with room in phase). -/
structure Center (x : ℋ (X 4)) : Prop where
  phase : Ev (|x 0| ≤ 6*d.σ)
  tail : Ev (‖X.tail x‖ < d.s.w)

/-- Window point with margins, e.g. any point on the entry core. -/
structure Inner (x : ℋ (X 4)) : Prop where
  phase : Ev (|x 0| ≤ 4*d.σ)
  tail : Ev (‖X.tail x‖ ≤ d.reach)

lemma qpos : 0 < d.q := mul_pos (by norm_num) d.mpos
lemma qlt : d.q < d.m := by unfold q; price only [d.mpos]

def core : ℋ (Set (X 4)) := {x | x 0 = d.entry ∧ ‖X.tail x‖ ≤ d.reach}

variable {x y : ℋ (X 4)}

lemma inner (hx : Ev (x ∈ d.core)) : d.Inner x := by
  obtain ⟨he, ht⟩ := Ev.and_iff.mp hx
  exact ⟨by unfold entry at he; vdom! [he, d.width], ht⟩

variable {d}

lemma Inner.margin (hx : d.Inner x) (h : d.s.K.Bd (-d.q) (y-x)) : d.Center y := by
  obtain ⟨hp, ht⟩ := hx
  refine ⟨?_, ?_⟩
  · have hq : d.δ < d.q := by unfold q; price only [d.pos, d.gap]
    vdom [h, hp, hq, d.mag]
  · have h' := h.tail; simp only [X.tail_sub] at h'
    vdom [h', ht, d.narrow, d.s.w_mag, d.qpos]

lemma Inner.center (hx : d.Inner x) : d.Center x :=
  hx.margin (by simp only [sub_self]; exact .zero)

namespace Center

lemma ball (hx : d.Center x) : Ev (‖x‖ < d.s.w) := by
  have h : Ev (|x 0| < d.s.w) := by
    vdom [hx.phase, d.width, d.mag, d.s.w_mag, d.pos, d.s.tiny.1]
  evt [h, hx.tail] with h ht
  rw [← X.cons_tail x, X.norm_cons]
  exact max_lt h ht

lemma box (hx : d.Center x) : Ev (x ∈ d.s.box) := by
  refine Ev.and_iff.mpr ⟨?_, hx.tail⟩
  change Ev (|x 0| < 0.40)
  vdom [hx.ball, d.s.w_small]

lemma small (hx : d.Center x) : Ev (‖x‖ ≤ 1) := by
  vdom [hx.ball, d.s.w_small]

end Center

/-! ## Projection of a pulse

Both the pre pulse and entry-plane lifts are periodized in spacetime,
but only after cutting off very close to the entry section. Essential
properties of these torus fields:

* retain true agreement on the core of the section and a thin zone
  about it;
* everything in the spectrum is close, to within the reciprocal scale
  of that zone, to the phase covector **on the section**.
-/

lemma Dir.stable {p q : ℋ (X 3)} (h : d.Dir p) {b} (hb : b < d.m)
    (hd : d.s.K.Bd b (q-p)) : d.Dir q := by
  have ht := hd.tail; simp only [X.tail_sub] at ht
  exact ⟨by vdom [h.tau, d.ok.freq, hb, hd],
    by vdom [h.eta, d.ok.freq, d.s.β_mag, hb, ht]⟩

end Stage

namespace Base.Pulse

variable {d : Stage} {R : ℋ ℝ} {a} (u : d.Pulse a R)

def circle : ℋ d.k.Field :=
  fun x i => roll (fun y => fog d.core (d.s.K.val ^ (-d.q)) y • u.wave y i) x

lemma projection (i) :
    d.s.K.Projection d.q d.core (fun x => u.wave x i) (fun x => u.circle x i) :=
  Scale.projection_roll d.qpos
    (Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hx => (d.inner hx).center.small) _

variable {x y : ℋ (X 4)}

lemma agrees (hx : Ev (x ∈ d.core)) (hy : Ev (dist y x ≤ d.s.K.val ^ (-d.q))) :
    Ev (u.circle =ᶠ[𝓝 y] u.wave) := by
  have h : Ev (∀ i, (fun z => u.circle z i) =ᶠ[𝓝 y] fun z => u.wave z i) :=
    eventually_all.mpr fun i => (u.projection i).agrees hx hy
  evt [h]
  exact (eventually_all.mpr h).mono fun _ e => funext e

lemma circle_supp (i) (hx : Ev (‖x‖ < 4)) (hn : Ev (u.circle x i ≠ 0)) :
    Ev (‖X.tail x‖ ≤ R) := by
  have p := u.projection i
  obtain ⟨y, hy, h⟩ := p.core hx fun he =>
    Ev.not_iff.mp hn (he.mono fun e => e.self_of_nhds)
  evt [u.supp ((d.inner hy).margin h).box, p.germ hx, hn] with hs he hn
  refine hs (fun hz => hn (he.self_of_nhds.trans ?_))
  simp [hz]

lemma core_eq (hx : Ev (x ∈ d.core)) :
    Ev (u.circle x = u.wave x) :=
  (u.agrees hx (by simp only [dist_self]; vdom)).mono fun e => e.self_of_nhds

lemma match_circle (hr : d.Span R) :
    d.Match d.entry u.wave (fun x => cuff R x • u.circle x) := by
  intro x hx he
  refine Scale.Negl.zero.congr ?_
  by_cases h : Ev (‖X.tail x‖ ≤ d.reach)
  · evt [u.core_eq (he.and h), u.supp hx, hr.pos] with eq hs hp
    rw [eq]
    by_cases hz : u.wave x = 0
    · rw [hz, smul_zero, sub_self]
    · rw [(cuff_in hp (hs hz)).self_of_nhds, one_smul, sub_self]
  · evt [Ev.not_iff.mpr h, u.supp hx, hr, hr.pos] with h hs hr hp
    have hz : u.wave x = 0 := by
      by_contra hn
      price! only [h, hs hn, hr.2, hp]
    rw [hz, (cuff_out hp (by price! only [h, hr.2, hp])).self_of_nhds, zero_smul, sub_self]

lemma cov_bound (hx : Ev (x ∈ d.core)) : d.s.K.Bd d.m (u.cov x) := by
  unfold cov
  dominance only [(u.phase x (d.inner hx).center.box).high.val, d.ok.freq]

/-- Every frequency is close to a phase covector on the core. -/
lemma spectrum (i) :
    d.s.K.RegT (fun x => u.circle x i) ∧
    d.s.K.SupT (a + 10*d.N) (fun x => u.circle x i) ∧
    ∀ k : ℋ (Z 4), d.s.K.Spec (fun x => u.circle x i) k →
      ∃ y : ℋ (X 4), Ev (y ∈ d.core) ∧ d.s.K.Bd d.q (lat k - u.cov y) := by
  have soft : d.s.K.Bd (0.1*d.m) d.s.S := by
    dominance only [d.s.huge, d.gate.soft, d.ok.freq, d.mpos]
  have hq : 0.1*d.m ≤ d.q := by unfold Stage.q; price only [d.mpos]
  obtain ⟨hs, hr, hf⟩ := (u.projection i).spectrum le_rfl d.qlt.le (a + 10*d.N) u.cov (by
    intro y hy
    refine ⟨u.cov_bound hy, fun x hx => ?_⟩
    -- Remove oscillations at frequency `u.cov y`. Slow phase on the
    -- patch; amplitude and cutoff have the right symbols too.
    have iy := d.inner hy
    have pd_eq : Ev (∀ j, pd j (fun z => d.s.M * u.φ z) y = u.cov y j) := by
      evt [(u.phase y iy.center.box).sm] with h
      exact fun j => pd_clm j (d.s.M • ContinuousLinearMap.id ℝ ℝ) (h.diff le_top)
    have shift := (affine_near (fun _ hz => u.wander (iy.margin hz).box soft) pd_eq hx hq
      (by unfold Stage.q; price only [d.mpos]) (by unfold Stage.q; price only [d.mpos])).kcis
    have c := iy.margin hx
    have v := ((u.amp_tame c.box soft).cap hq).apply i
    have g := fog_tame (K := d.s.K) (r := d.s.K.val ^ (-d.q))
      (by vdom) (p := d.q) (by vdom) d.core x
    refine ((g.sym.ksmul (shift.kmul v.sym)).kmono (by simp)).congr ?_
    evt [(u.projection i).germ (x := x) (by vdom [c.small])] with he
    filter_upwards [he] with z hz
    rw [Pi.mul_apply, hz, mul_smul_comm]
    unfold Torus.wave wave osc
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, ← mul_add,
      ← Complex.ofReal_add, neg_dotProduct, dotProduct_comm (u.cov y), neg_add_eq_sub])
  exact ⟨hr, fun x => (hs x).kval, hf⟩

lemma cov_dir (hx : Ev (x ∈ d.core)) :
    d.Dir (X.tail (u.cov x)) := by
  have h := u.phase x (d.inner hx).center.box
  constructor
  · change ¬ ordinary.Dom _ (d.s.M * pd 1 u.φ x - d.s.M)
    simp only [← mul_sub_one]
    have ht : ¬ ordinary.Dom (1 : ℋ ℝ) (pd 1 u.φ x - 1) := h.tau_near
    dominance only [ht, d.nonzero]
  · refine .pi fun i => ?_
    change ordinary.Dom (d.s.M * pd i.succ.succ u.φ x) _
    have he : ordinary.Dom (pd i.succ.succ u.φ x) d.s.β := h.eta i
    dominance only [he]

/-- Projection has good traces on all sections. -/
lemma trace (z : ℋ ℝ) : d.Trace z (a + 10*d.N) u.circle := by
  refine ⟨fun i => (u.spectrum i).1, fun i => (u.spectrum i).2.1, fun i k hk => ?_⟩
  obtain ⟨hr, -, hs⟩ := u.spectrum i
  obtain ⟨j, hj, hk'⟩ := hk.of_atU hr
  obtain ⟨x, hx, he⟩ := hs j hk'
  refine (u.cov_dir hx).stable d.qlt (he.tail.congr ?_)
  evt [hj]; rw [X.tail_sub, ← hj]; rfl

end Base.Pulse

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Cross
