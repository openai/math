module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Single
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.March
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Test
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Model
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailAdapter
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Incoming probe rows

Cd3, Cf, Xp2. Apply the WKB construction to the probe geometry, separately
per direction of variation. Keep the family (a first-order germ in an
ordinary real parameter), not just the base and tangent, for convenience.

`Rig` is a station equipped with a pose and deployment. Supply:
* a direction (song, exponent), with its tail optics;
* a label seed and a truncation order.

This is a row. We get a fundamental incoming packet in Eulerian coordinates,
good up to an overlap strictly before the focus. Its ordinary all-jets
estimates are local on the wedge, NOT uniform up to the red ray; more
delicate estimates there will use the exact formula in lane coordinates.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
namespace Generic.Waves
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Stab SmoothBranching.Stab SmoothBranching.Stab.Laser Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Cal
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
open scoped SmoothBranching.FastInstances.Normed WaveFast

sb_fix_matrix

namespace Solo
open scoped SmoothBranching.Ultra.Grow

local notation "δ" => Wedge.delta
local notation "Z" => V 4

/-! ## Settings -/

structure Rig (e : Cal.Env) where
  s : Show e.θ
  M : Mold
  pose : Pose
  deploy : Deployment
  laser : Bool

structure Dir (θ : Turf) where
  song : Song θ
  ν : ℝ

variable {e : Cal.Env}

namespace Rig

variable (r : Rig e)

abbrev τ := r.s.toTake
abbrev f := r.deploy.fleet r.s r.pose

/-- Wedge leaving some room in both directions for cap level. -/
def D := r.M.D r.s.view 1.9 1.9

def C : Focus.Crossing SymIx where
  f := r.f
  D := r.D
  l := Test.l r.τ
  h := r.pose.f

abbrev φ := Packet.shaft r.s r.pose r.deploy

lemma φ_eq : r.φ = r.C.phase := rfl

def deck (p : Dir e.θ) : TailDeck e.θ 1 where
  τ := r.τ
  f := r.f
  i := 0
  shape := r.pose.f
  P := (r.s.scene.env r.s.u).uncurry
  ν := p.ν
  song := p.song
  dP := (r.s.scene.denv r.s.u p.song.u).uncurry

def tray (gap : ℝ) := r.f.tray 0 2 gap

/-- Incoming lane on which we read WKB. -/
def gate (gap : ℝ) : Set Z :=
  {x | (∃ l, r.f.On 0 .back l x) ∧ r.f.inv x ∈ r.tray gap}

/-- All inputs on rig geometry and station, regardless of row. -/
structure SetUp [Stage] [Cusp.Engine] [Gear.Climate] : Prop where
  rendered : Rendered e r.laser r.s
  vocal : Vocal r.s r.s.toTake r.M
  setup : Packet.Setup e r.laser r.s r.M r.pose r.deploy

structure Firm : Prop where
  crossing : r.C.OK
  background : Test.Background r.s r.M
  inner : r.D ⊆ r.M.D r.s.view 2 2

structure Tuned (p : Dir e.θ) : Prop where
  firm : r.Firm
  works {gap} : 0 < gap → (r.deck p).Works 2 gap
  dl {x} (hx : x ∈ r.D) : ContDiffAt ℝ ∞ (Test.dl r.τ p.song) x

variable {r}

lemma Firm.fleet (h : r.Firm) : r.f.BaseCore r.D := h.crossing.fleet

namespace SetUp

variable [Stage] [Cusp.Engine] [Gear.Climate]
variable (h : r.SetUp)
include h

lemma weights : r.s.rates.Weights := h.vocal.base_on.aligned.valid.weights

lemma inner : r.D ⊆ r.M.D r.s.view 2 2 :=
  r.M.D_subset h.weights (by norm_num) (by norm_num)

lemma metric {x} (hx : x ∈ r.M.cap 2) : r.f.g x = r.τ.I x :=
  h.vocal.west (h.vocal.built.inside x (le_of_lt hx)).le

variable [Tracks] [RegularityAPI]

lemma fleet {u w : ℝ} (hu : |u| < 2) (hw : |w| < 2) :
    r.f.BaseCore (r.M.D r.s.view u w) :=
  (h.setup.valid.license.core h.vocal.built (fun _ => h.vocal.smooth_i) hu hw).toBaseCore

open EAlg.Reduced in
lemma principal {x} (hx : x ∈ r.M.cap 2) :
    ∃ d : ℝ, d ≠ 0 ∧ (Test.l r.τ x).a = d • (r.f.g x)⁻¹ := by
  rw [Test.l_eq, Test.state_eq, h.metric hx]
  change ∃ d : ℝ, d ≠ 0 ∧ psym (r.τ.u.uncurry x) = d • (decode _)⁻¹
  refine ⟨_, ?_, psym_decode _⟩
  have g := ((Test.background h.vocal).good hx).goodA.2
  intro hz
  rw [psym_decode, hz, zero_smul] at g
  exact neg_ne_zero.mpr one_ne_zero g.symm

lemma firm : r.Firm := by
  have b := Test.background h.vocal
  refine ⟨⟨h.fleet (by norm_num) (by norm_num),
      fun x hx => (b.smooth_l (h.inner hx)).contDiffWithinAt,
      fun x hx => h.principal ((r.M.mem_D ..).mp (h.inner hx)).1, ?_⟩, b, h.inner⟩
  have pose := h.setup.valid.pose
  filter_upwards [(pose.cd.continuous_deriv (by decide)).continuousAt.eventually_ne
    pose.pos.ne'] with x hx using ⟨pose.cd.contDiffAt, hx⟩

lemma pitch {l : Label} (hl : r.f.size l ≤ 2) : deriv r.pose.f l.1 ≠ 0 := by
  refine (h.setup.valid.pitch l.1 ?_).ne'
  have p := h.firm.fleet.width_pos
  change |l.1| ≤ 5 * r.f.width
  have e := (div_le_iff₀ (pow_pos p 2)).mp hl
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  linarith [sq_nonneg (rad l.2), sq_nonneg r.f.width]

lemma deck_setup {p : Dir e.θ} (hp : -(0.4 * e.θ.α) < p.ν) (hr : p.song.rates = 0)
    (hw : (p.song = 0 ∧ p.ν = 0) ∨
      WInput .base r.τ r.M.lo p.song (r.deck p).run.v) :
    (r.deck p).Setup r.s r.M 2 :=
  ⟨h.vocal, rfl, rfl, ⟨r.D,h.firm.fleet,h.inner⟩, ⟨_,h.setup.valid.tail⟩,
    by norm_num, fun _ hl => ⟨h.setup.valid.pose.cd.contDiffAt,h.pitch hl⟩, hp, hr, hw,
    .inr (.inl ⟨rfl,rfl⟩)⟩

variable [TailAdapterAPI]

lemma tune {p : Dir e.θ} (hp : -(0.4 * e.θ.α) < p.ν) (hr : p.song.rates = 0)
    (hw : WInput .base r.τ r.M.lo p.song (r.deck p).run.v) :
    r.Tuned p where
  firm := h.firm
  works hg := (h.deck_setup hp hr (.inr hw)).works hg
  dl {x} hx := by
    have s := h.inner hx
    have g := h.firm.background
    have cd := Reduced.lin_cd (g.good_state ((r.M.mem_D ..).mp s).1)
    exact ((cd.fderiv_right (by decide)).comp x (g.smooth s)).clm_apply
      (Test.smooth_dstate h.vocal hw s)

end SetUp

/-! ## Charts -/

variable {p : Dir e.θ} {a : ℝ} {x : Z}

lemma mem_gate (h : r.Firm) {l} (ho : r.f.On 0 .back l x) :
    x ∈ r.gate a ↔ r.f.size l < 2 ∧ x 0 + a < r.f.clock 0 l.1 := by
  have e := h.fleet.toGeometry.inv_eq ho
  have e₁ : r.f.inv x 1 = l.1 := by rw [e]; rfl
  have e₂ : Label.unpack (r.f.inv x) = l := by rw [e,Label.unpack_pack]
  change ((∃ _, _) ∧ r.f.size _ < 2 ∧ x 0 + a < r.f.clock 0 _) ↔ _
  rw [e₁,e₂,and_iff_right (by exact ⟨l,ho⟩)]

lemma Firm.gate_subset (h : r.Firm) : r.gate a ⊆ r.D := by
  rintro x ⟨⟨_,ho⟩,_⟩; exact h.fleet.back ho

lemma Firm.on_gate (h : r.Firm) (hx : x ∈ r.gate a) :
    r.f.On 0 .back (r.f.label x) x :=
  hx.1.elim fun _ ho => by rw [h.fleet.toGeometry.on_label ho]; exact ho

lemma phase_base (r : Rig e) (p : Dir e.θ) (a : ℝ)
    (hp : (r.deck p).Works 2 a) :
    (r.deck p).phase 0 = r.φ := hp.phase_zero

lemma euler_base (r : Rig e) (p : Dir e.θ) :
    (r.deck p).euler 0 = Test.l r.τ := by
  funext x
  rw [Test.l_eq, Test.state_eq, TailDeck.euler_zero]
  rfl

namespace Tuned

variable (hp : r.Tuned p) (ha : 0 < a)
include hp ha

lemma point (hx : x ∈ r.gate a) : (r.deck p).Point (r.f.inv x) x :=
  (hp.works ha).point hx.2 (hp.firm.fleet.toGeometry.map_inv (hp.firm.on_gate hx)).symm

lemma gate_open : IsOpen (r.gate a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have t := (hp.works ha).good.openPast.isOpen.mem_nhds hx.2
  have c : ContinuousAt r.f.inv x := by
    have c := (hp.point ha hx).ζ_cd.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds tendsto_id)
    exact (hp.works ha).ζ_zero ▸ c
  filter_upwards [hp.firm.fleet.toGeometry.near_on (hp.firm.on_gate hx), c.eventually t]
    with y hy ty using ⟨⟨_,hy⟩,ty⟩

lemma phase (hx : x ∈ r.gate a) :
    ContDiffAt ℝ ∞ r.φ x ∧ grad r.φ x ≠ 0 := by
  have P := hp.point ha hx
  rw [← phase_base _ _ _ (hp.works ha)]
  exact ⟨P.phase_cd.comp (f := fun x => (0,x)) x (contDiffAt_const.prodMk contDiffAt_id),
    P.nonzero⟩

lemma deuler (hx : x ∈ r.gate a) :
    HasDerivAt (fun s => (r.deck p).euler s x) (Test.dl r.τ p.song x) 0 := by
  let d := r.deck p
  have u : δ d.u = p.song.u.uncurry :=
    funext fun _ => (hasDerivAt_linearize ..).deriv
  have j := First.dj2 ((hp.point ha hx).u_cd.of_le (by decide))
  rw [u] at j
  have t := (hasDerivAt_linearize (d.P x) (d.dP x)).prodMk j
  let z (s : ℝ) := (d.param s x, j2 (d.u s) x)
  change HasDerivAt z (Test.dstate ..) 0 at t
  have e : z 0 = Test.state r.τ x := by
    dsimp only [z]; rw [TailDeck.u_zero, TailDeck.param_zero, Test.state_eq]; rfl
  rw [Test.dl, ← e]
  exact ((Reduced.lin_cd (hp.point ha hx).good).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt 0 t

end Tuned

end Rig

lemma rechart_emit {I : Type} [Fintype I] [DecidableEq I] {ζ : Z → Z} {x y : Z} {d : ℝ}
    {l l' : Z → LC I ℝ} (g : Rechart ζ x y d (l x) (l' y)) {u : Z → I → ℂ}
    (hu : ContDiffAt ℝ 2 u y) :
    emit l' u y = d • emit l (u ∘ ζ) x := by
  have c : ContDiffAt ℝ 2 (u ∘ ζ) x := (g.eq.symm ▸ hu).comp x g.cd
  have e (L : ℂ →L[ℝ] ℝ) :
      fanout L (emit l' u y) = fanout L (d • emit l (u ∘ ζ) x) := by
    rw [map_smul, emit_window _ _ hu, emit_window _ _ c]
    exact g.resid ((fanout L).contDiff.comp_contDiffAt _ hu)
  exact funext fun i => Complex.ext (congrFun (e Complex.reCLM) i)
    (congrFun (e Complex.imCLM) i)

/-! ## Rows -/

structure Row (r : Rig e) where
  dir : Dir e.θ
  gap : ℝ
  cost : ℕ
  seed : Hy March.Seed
  n : Hy ℕ

variable {r : Rig e}

namespace Row
open SmoothBranching.Extensions

variable (m : Row r)

abbrev deck := r.deck m.dir

def march : March.Row SymIx where
  run := m.deck.run
  D := r.tray m.gap
  b := m.seed
  cost := m.cost

structure Sharp : Prop where
  tune : r.Tuned m.dir
  pos : 0 < m.gap
  ready : m.march.Snapshot m.n

open Classical in
def amp : Hy (ℝ → Wave) :=
  fun s x => if x ∈ r.gate m.gap then m.march.amp m.n s (m.deck.ζ s x) else 0

def field : Hy (ℝ → Wave) :=
  fun s => Focus.modulate (m.deck.phase s) (m.amp s)

def light : Hy Wave := m.field 0
def dlight : Hy Wave := δ m.field

def leak : Hy Wave := emit r.C.l m.light
def dleak : Hy Wave := emit r.C.l m.dlight + emit (Test.dl r.τ m.dir.song) m.light

lemma amp_gate [UIdx] {x} (hx : x ∈ r.gate m.gap) (s) :
    m.amp s x = m.march.amp m.n s (m.deck.ζ s x) := ite_eq_left hx

lemma field_gate [UIdx] {x} (hx : x ∈ r.gate m.gap) (s) :
    m.field s x = m.march.signal m.n s (m.deck.ζ s x) := by
  rw [field, Focus.modulate, m.amp_gate hx]; rfl

namespace Sharp

variable {m} (h : m.Sharp)

include h

lemma gate_open : IsOpen (r.gate m.gap) := h.tune.gate_open h.pos
lemma works : m.deck.Works 2 m.gap := h.tune.works h.pos
lemma point {x} (hx : x ∈ r.gate m.gap) : m.deck.Point (r.f.inv x) x :=
  h.tune.point h.pos hx

lemma demod [UIdx] : Focus.demod r.φ m.light = m.amp 0 := by
  rw [light, field, Rig.phase_base _ _ _ h.works, Focus.demod_modulate]

end Sharp

variable {m}

/-- Two rows with shared base data yield the same base wave exactly. -/
lemma same {m' : Row r} [UIdx] (hg : m.gap = m'.gap) (hb : m.seed 0 = m'.seed 0)
    (hn : m.n = m'.n) :
    m.amp 0 = m'.amp 0 ∧ m.light = m'.light := by
  have r_eq : m.deck.run.Same m'.deck.run :=
    m'.deck.vary_same _ _ _
  have ζ : m.deck.ζ 0 = m'.deck.ζ 0 := m'.deck.vary_ζ_zero _ _ _
  have ph : m.deck.phase 0 = m'.deck.phase 0 := by
    simp only [TailDeck.phase, ζ, TailRun.phase_zero, r_eq.φ]
  have ma : m.march.amp m.n 0 = m'.march.amp m'.n 0 := by
    change (March.march _ _ _ m.n).amp 0 = _
    rw [hn]
    exact (March.same r_eq hb _ _).1
  have a : m.amp 0 = m'.amp 0 := by funext x; rw [amp,amp,ma,ζ,hg]
  exact ⟨a, by rw [light, light, field, field, ph, a]⟩

/-! ## On ordinary lanes -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.TJetAt.of_near
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → X → E} {z : X} {x : Hy X} {B : Budget} {w : Hy ℝ}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (0,z))
    (hx : Near (𝓝 z) x) (hw : 1 ≲[B] w) :
    TJetAt B w 1 f x := by
  have t : TJetAt B w 1 (fun s (_ : X) => s) x := by
    simpa using TJetAt.linearize (a := 1) (x := x) .zero
      (.const (by simpa using hw) : AllJetAt B (w*1) (fun _ => (1:ℝ)) x)
  exact (t.prodMk (.stationary (.of_near contDiffAt_id hx))).smooth hf ((Near.const _).prodMk hx)

variable (m)
abbrev price : Hy ℝ := K ^ m.cost

lemma price_ge [UIdx] : 1 ≤ m.price := one_le_pow₀ March.K_one

lemma price_lower : 1 ≲[Budget.base] m.price :=
  .of_le (.of_forall zero_le_one) (.of_forall m.price_ge)
lemma price_poly : m.price ≲[poly] 1 := Budget.PowClosed.const _ K_poly

variable {m}

namespace Sharp

variable (h : m.Sharp)
  {z : Z} {x : Hy Z} (hz : z ∈ r.gate m.gap) (hx : Near (𝓝 z) x)

private lemma rate_bound {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hx : Near (𝓝 z) x) (B : Budget) :
    u (m.deck.ζ 0 x 0) ≲[B] 1 := by
  have t := hx.map (continuous_apply 0).continuousAt
  have e := (AllJetAt.of_near (b := B) hu.contDiffAt t).val
  change u (x 0) ≲[B] 1
  simp only [Real.norm_eq_abs] at e; ugrow [e]

private lemma bound_weight (hx : Near (𝓝 z) x) (B : Budget) :
    m.march.weight (m.deck.ζ 0 x 0) ≲[B] m.price :=
  (rate_bound (u := m.march.run.v) (by unfold TailRun.v; fun_prop)
    hx B |>.trans (.of_le (.of_forall zero_le_one) (.of_forall m.price_ge))).add (.refl _)

include h hz hx

lemma mem_ζ : Ev (m.deck.ζ 0 x ∈ m.march.D) := by
  simp only [h.works.ζ_zero]
  filter_upwards [hx (h.gate_open.mem_nhds hz)] with i hx using hx.2

lemma jet_ζ : TJetAt .base m.price 1 m.deck.ζ x :=
  .of_near (h.point hz).ζ_cd hx m.price_lower

lemma jet_phase : TJetAt .base m.price 1 m.deck.phase x :=
  .of_near (h.point hz).phase_cd hx m.price_lower

lemma read_amp :
    Ev (Function.uncurry m.amp =ᶠ[𝓝 (0,x)]
      (fun q => m.march.amp m.n q.1 (m.deck.ζ q.1 q.2))) := by
  filter_upwards [hx (h.gate_open.mem_nhds hz)] with i hx
  filter_upwards [continuousAt_snd.eventually (h.gate_open.mem_nhds hx)] with q hq
  exact m.amp_gate hq _

omit h hz in
private lemma bound_gain (B : Budget) :
    m.march.gain (m.deck.ζ 0 x 0) ≲[B] 1 :=
  rate_bound (by unfold March.Row.gain TailRun.η TailRun.M; fun_prop) hx B

lemma diff : TJetAt .base m.price March.blur
    (fun s y => m.amp s y - m.march.leading s (m.deck.ζ s y)) x := by
  have t := h.ready.diff (h.mem_ζ hz hx)
  have e := (h.jet_ζ hz hx).comp_left (t.mono_w (bound_weight hx _))
  refine (e.mono (by ugrow [bound_gain (m := m) hx Budget.base])).congr ?_
  filter_upwards [h.read_amp hz hx] with i hi
  filter_upwards [hi] with y hy using congrArg (· - _) hy

variable [RetAPI]

lemma jet_amp : TJetAt .base m.price 1 m.amp x :=
  (((h.jet_ζ hz hx).comp_left ((h.ready.jet_amp (h.mem_ζ hz hx)).mono_w (bound_weight hx _))
    ).mono (rate_bound (by unfold TailRun.M; fun_prop) hx _)).congr (h.read_amp hz hx)

lemma demod_light : AllJetAt .base 1 (Focus.demod r.φ m.light) x := by
  exact (h.jet_amp hz hx).base.congr (.of_forall (by intro; rw [h.demod]))

lemma demod_dlight : AllJetAt .base (K ^ (m.cost + 1)) (Focus.demod r.φ m.dlight) x := by
  simp only [← Rig.phase_base _ _ _ h.works, pow_succ']
  exact (First.jet_demod_delta (h.jet_phase hz hx)
    (h.jet_amp hz hx)).mono (by simp only [mul_one]; exact .refl _)

lemma jet_field : TJetAt poly 1 1 m.field x :=
  (March.jet_modulate ((h.jet_phase hz hx).mono_budget poly.base_le)
    ((h.jet_amp hz hx).mono_budget poly.base_le)).mono_w m.price_poly

end Sharp

/-! ## The residual formula -/

variable (m)

def res : Hy (ℝ → Wave) :=
  fun s => emit (m.deck.euler s) (m.field s)

lemma res_zero [UIdx] : m.res 0 = m.leak := by
  rw [res, Rig.euler_base]; rfl

def rayRes : Hy (ℝ → Wave) := March.box m.march.run (m.march.signal m.n)

namespace Sharp

variable {m} (h : m.Sharp)
include h

variable [UIdx] {x : Z}

lemma chart_signal (hx : x ∈ r.gate m.gap) :
    Function.uncurry m.field =ᶠ[𝓝 (0,x)]
      (fun p => m.march.signal m.n p.1 (m.deck.ζ p.1 p.2)) := by
  filter_upwards [continuousAt_snd.eventually (h.gate_open.mem_nhds hx)] with z hz
  exact m.field_gate hz _

lemma chart_cd (hx : x ∈ r.gate m.gap) {k : ℕ}
    (hc : ContDiffAt ℝ k (Function.uncurry (m.march.signal m.n)) (0,m.deck.ζ 0 x)) :
    ContDiffAt ℝ k (Function.uncurry m.field) (0,x) :=
  (hc.comp (f := fun p : ℝ × Z => (p.1,m.deck.ζ p.1 p.2)) (0,x)
    (contDiffAt_fst.prodMk ((h.point hx).ζ_cd.of_le (WithTop.coe_le_coe.mpr le_top)))).congr_of_eventuallyEq
    (h.chart_signal hx)

end Sharp

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo.emit_germ {I : Type} [Fintype I] {l : Z → LC I ℝ}
    {u v : Z → I → ℂ} {x : Z} (e : u =ᶠ[𝓝 x] v) :
    emit l u x = emit l v x := by
  have j : j2 u x = j2 v x :=
    Prod.ext (Prod.ext e.self_of_nhds (funext fun _ => e.pd_eq))
      (funext fun i => funext fun j => e.pds_eq (l := [i,j]))
  rw [emit,emit,j]

namespace Sharp

variable {m} (h : m.Sharp)
include h

lemma res_formula [UIdx] {x} (hx : x ∈ r.gate m.gap)
    (hc : March.Twice (m.march.signal m.n) (m.deck.ζ 0 x)) :
    Function.uncurry m.res =ᶠ[𝓝 (0,x)]
      (fun p => (m.deck.d p.2)⁻¹ • m.rayRes p.1 (m.deck.ζ p.1 p.2)) := by
  have z : Tendsto (fun p : ℝ × Z => (p.1,m.deck.ζ p.1 p.2))
      (𝓝 (0,x)) (𝓝 (0,m.deck.ζ 0 x)) :=
    continuousAt_fst.prodMk_nhds (h.point hx).ζ_cd.continuousAt
  filter_upwards [(h.point hx).rechart_right, z.eventually (March.eventually_slice hc),
      eventually_eventually_nhds.mpr (h.chart_signal hx)] with ⟨s,y⟩ g c hy
  have e := rechart_emit g c
  have v : m.field s =ᶠ[𝓝 y] m.march.signal m.n s ∘ m.deck.ζ s :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hy
  change m.rayRes s (m.deck.ζ s y) = m.deck.d y • _ at e
  rw [e, inv_smul_smul₀ (m.deck.d_pos y).ne']
  exact emit_germ v

lemma dleak_eq [UIdx] {x} (hx : x ∈ r.gate m.gap)
    (hc : ContDiffAt ℝ 3 (Function.uncurry m.field) (0,x)) :
    m.dleak =ᶠ[𝓝 x] δ m.res := by
  have e := First.delta_emit
    (mem_of_superset (h.gate_open.mem_nhds hx) fun _ => h.tune.deuler h.pos)
    hc
  rw [Rig.euler_base] at e
  exact e.symm

variable [RetAPI] {z : Z} {x : Hy Z} (hz : z ∈ r.gate m.gap) (hx : Near (𝓝 z) x)
include hz hx

lemma jet_res : TJetAt poly 1 (March.error m.n) m.res x := by
  have j := h.ready.residual (h.mem_ζ hz hx)
  have j' := ((h.jet_ζ hz hx).mono_budget poly.base_le).comp_left
    (j.mono_w (bound_weight hx _))
  have c : ContDiffAt ℝ ∞ (fun x => (m.deck.d x)⁻¹) z := by
    refine ContDiffAt.inv ?_ (m.deck.d_pos _).ne'
    unfold TailDeck.d Frame.Rates.d Frame.Rates.dil
    fun_prop
  have v := ((TJetAt.stationary (.of_near c hx)).smul j').mono_w m.price_poly
  refine (v.mono (by ugrow [bound_gain (m := m) hx poly])).congr ?_
  filter_upwards [hx (h.gate_open.mem_nhds hz),
    March.jet_twice (h.ready.jet_signal (h.mem_ζ hz hx))] with i hx hc
  exact h.res_formula hx hc

omit [RetAPI] hz hx in
private lemma quick {f : Hy Wave} (jf : AllJetAt poly (March.error m.n) f x) :
    Quick f x := fun k =>
  ⟨(jf k).cd, by ugrow [(jf k).bound, March.error_tiny h.ready.near]⟩

lemma leak : Quick m.leak x :=
  h.quick ((h.jet_res hz hx).base.congr (.of_forall (by intro; rw [res_zero])))

lemma dleak : Quick m.dleak x := by
  have j := (h.jet_res hz hx).tan
  simp only [one_mul] at j
  refine h.quick (j.congr ?_)
  filter_upwards [hx (h.gate_open.mem_nhds hz), (h.jet_field hz hx).cd 3] with i hx hc
  exact h.dleak_eq hx hc

end Sharp
end Row

/-! ## Up to the coupling slab -/

namespace Row

/-- Footprint of the label seed. -/
def Narrow (m : Row r) (w : ℝ) : Prop :=
  Ev (∀ y ∈ m.march.D, w ≤ r.f.size (Label.unpack y) →
    March.Hush m.seed (sp y))

variable [RetAPI] {m : Row r}

lemma Sharp.hush_gate [UIdx] (h : m.Sharp) {x} (hx : x ∈ r.gate m.gap)
    (hq : March.Hush m.seed (sp (r.f.inv x))) :
    March.Hush m.amp x := by
  have j := (h.ready.support hx.2 hq).1
  have c : Tendsto (fun p : ℝ × Z => (p.1,m.deck.ζ p.1 p.2))
      (𝓝 (0,x)) (𝓝 (0,r.f.inv x)) := by
    rw [show r.f.inv x = m.deck.ζ 0 x from (h.point hx).preimage.symm]
    exact continuousAt_fst.prodMk_nhds (h.point hx).ζ_cd.continuousAt
  filter_upwards [c.eventually j, continuousAt_snd.eventually (h.gate_open.mem_nhds hx)]
    with ⟨s,y⟩ hy hg
  exact (m.amp_gate hg s).trans hy

structure Quiet [UIdx] (m : Row r) (x : Z) : Prop where
  amp : m.amp 0 x = 0
  damp : δ m.amp x = 0
  light : m.light x = 0
  dlight : m.dlight x = 0

lemma Sharp.narrow (h : m.Sharp) {w} (hw : m.Narrow w) :
    Ev (∀ x, (∃ l, r.f.On 0 .back l x ∧ r.f.size l < w) ∨ m.Quiet x) := by
  filter_upwards [hw] with i hi x
  apply or_iff_not_imp_left.mpr
  intro hx
  have v (a : ℝ → Wave) (e : (fun s => a s x) =ᶠ[𝓝 0] 0) :
      a 0 x = 0 ∧ δ a x = 0 :=
    ⟨e.self_of_nhds, e.deriv_eq.trans (by simp)⟩
  have e : (fun s => m.amp s x) =ᶠ[𝓝 0] 0 := by
    by_cases hg : x ∈ r.gate m.gap
    · apply (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
        (h.hush_gate hg (hi _ hg.2 ?_))
      rw [Fleet.inv,Label.unpack_pack]
      exact le_of_not_gt fun hlt => hx ⟨_,h.tune.firm.on_gate hg,hlt⟩
    · exact .of_forall fun s => ite_eq_right hg
  have f : (fun s => m.field s x) =ᶠ[𝓝 0] 0 := by
    filter_upwards [e] with s he
    change m.amp s x = 0 at he
    rw [field, Focus.modulate, he, smul_zero]; rfl
  exact ⟨(v _ e).1, (v _ e).2, (v _ f).1, (v _ f).2⟩

end Row

/-! ## Local estimates -/

/-- Agreement through a standard neighborhood. -/
def Germ {E : Type*} (x : Z) (f g : Hy (Z → E)) : Prop :=
  ∃ U ∈ 𝓝 x, Ev (EqOn f g U)

namespace Germ

variable {E : Type*} {f g k : Hy (Z → E)} {x : Z}

lemma halo (h : Germ x f g) {y : Hy Z} (hy : Near (𝓝 x) y) : Ev (f =ᶠ[𝓝 y] g) := by
  obtain ⟨U,hU,e⟩ := h
  filter_upwards [hy (eventually_mem_nhds_iff.mpr hU),e] with i hy ei
  exact ei.eventuallyEq_of_mem hy

lemma refl (x : Z) (f : Hy (Z → E)) : Germ x f f :=
  ⟨_, univ_mem, .of_forall fun _ => rfl⟩

lemma symm (h : Germ x f g) : Germ x g f :=
  let ⟨_,u,e⟩ := h
  ⟨_,u,e.mono fun e => e.symm⟩

lemma trans (h : Germ x f g) (h' : Germ x g k) : Germ x f k := by
  obtain ⟨U,u,e⟩ := h
  obtain ⟨V,v,e'⟩ := h'
  refine ⟨_,inter_mem u v,?_⟩
  filter_upwards [e,e'] with i e e' z hz using (e hz.1).trans (e' hz.2)

lemma eventually (h : Germ x f g) : ∀ᶠ y in 𝓝 x, Germ y f g :=
  let ⟨_,u,e⟩ := h
  (eventually_mem_nhds_iff.mpr u).mono fun _ v => ⟨_,v,e⟩

lemma add [Add E] {f' g' : Hy (Z → E)} (h : Germ x f g) (h' : Germ x f' g') :
    Germ x (f + f') (g + g') := by
  obtain ⟨U,u,e⟩ := h
  obtain ⟨V,v,e'⟩ := h'
  refine ⟨_,inter_mem u v,?_⟩
  filter_upwards [e,e'] with i e e' z hz using congrArg₂ _ (e hz.1) (e' hz.2)

lemma waves {f g : Hy Wave} (h : Germ x f g) (l : Z → LC SymIx ℝ) :
    Germ x (emit l f) (emit l g) := by
  obtain ⟨U,u,e⟩ := h
  refine ⟨_, interior_mem_nhds.mpr u, ?_⟩
  filter_upwards [e] with i e z hz using emit_germ
    (e.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hz))

end Germ

lemma emit_nil (l : Z → LC SymIx ℝ) : emit l 0 = 0 := by
  funext x
  have j : j2 (0 : Wave) x = 0 := Prod.ext
    (Prod.ext rfl (funext fun _ => pd_zero)) (funext fun i => funext fun j =>
      pds_zero (l := [i,j]))
  rw [emit,j,← LC.residL_apply,map_zero]; rfl

/-- All-jet bounds at a point in the halo sense. -/
def Satin (x : Z) (φ : Z → ℝ) (A : Hy ℝ) (u : Hy Wave) :=
  ∀ y : Hy Z, Near (𝓝 x) y → AllJetAt .base A (Focus.demod φ u) y

structure Calm (x : Z) (u R : Hy Wave) : Prop where
  regular (y : Hy Z) (hy : Near (𝓝 x) y) : AllJetAt poly 1 u y
  fades : Fades u x
  quick (y : Hy Z) (hy : Near (𝓝 x) y) : Quick R y

section
variable {x : Z} {φ : Z → ℝ} {A : Hy ℝ} {u v R S : Hy Wave}

lemma Satin.congr (h : Satin x φ A u) (e : Germ x v u) : Satin x φ A v := by
  intro y hy
  refine (h y hy).congr ?_
  filter_upwards [e.halo hy] with i he
  filter_upwards [he] with z hz
  rw [Focus.demod, Focus.demod, hz]

lemma Satin.zero : Satin x φ A 0 := by
  intro y _
  refine AllJetAt.zero.congr (.of_forall (.of_forall fun _ => smul_zero _))

lemma Calm.congr (h : Calm x u R) (e : Germ x v u) (a : Germ x S R) : Calm x v S where
  regular y hy := (h.regular y hy).congr (e.halo hy)
  fades := let ⟨_,hu,g⟩ := e; h.fades.congr hu g
  quick y hy n := by
    have ey := a.halo hy
    have j : Ev (jnorm n S y = jnorm n R y) := by
      filter_upwards [ey] with i e using jnorm_congr e
    obtain ⟨c, q⟩ := h.quick y hy n
    refine ⟨?_, by ugrow [q, Budget.Bound.of_ev_eq (b := poly) j]⟩
    filter_upwards [ey,c] with i e c using c.congr_of_eventuallyEq e

lemma Calm.zero : Calm x 0 0 where
  regular _ _ := .zero
  fades := .zero _
  quick y _ n := by
    have e : AllJetAt poly 0 (0 : Hy Wave) y := .zero
    exact ⟨(e n).cd, by ugrow [(e n).bound]⟩

end

namespace Row

/-- A prepared incoming row. The label seed is supported in a narrow
aperture; work up to a time still strictly before this aperture's launch. -/
structure Ready (m : Row r) (stop w : ℝ) : Prop extends m.Sharp where
  narrowSeed : m.Narrow w
  small : w < 2
  gap_lt {l} : r.f.size l ≤ w → stop + m.gap < r.f.clock 0 l.1

namespace Ready

variable [RetAPI] {m : Row r} {stop w} (g : m.Ready stop w)
include g

lemma hush {x : Z} (hf : x ∈ r.f.field) (ht : x 0 ≤ stop)
    (hx : x ∉ r.gate m.gap) :
    Germ x m.light 0 ∧ Germ x m.dlight 0 := by
  have l := g.tune.firm.fleet.toGeometry.off_tag (i := 0) (s := .back) hf
    (g.small.trans (by norm_num))
    (fun l hw ho => hx ((Rig.mem_gate g.tune.firm ho).mpr
      ⟨hw.trans_lt g.small, (add_le_add_left ht _).trans_lt (g.gap_lt hw)⟩))
    (fun l hw he => (g.gap_lt hw).not_ge ((show r.f.clock 0 l.1 ≤ x 0 by rw [he]; exact le_rfl
      ).trans (ht.trans (le_add_of_nonneg_right g.pos.le))))
  constructor
  · refine ⟨_,l,?_⟩
    filter_upwards [g.toSharp.narrow g.narrowSeed] with i s y hy
    rcases s y with ⟨l,h,hw⟩ | q
    · exact (hw.not_ge (hy l h).le).elim
    exact q.light
  · refine ⟨_,l,?_⟩
    filter_upwards [g.toSharp.narrow g.narrowSeed] with i s y hy
    rcases s y with ⟨l,h,hw⟩ | q
    · exact (hw.not_ge (hy l h).le).elim
    exact q.dlight

lemma satin {x} (hf : x ∈ r.f.field) (ht : x 0 ≤ stop) :
    Satin x r.φ 1 m.light ∧ Satin x r.φ (K ^ (m.cost+1)) m.dlight := by
  by_cases hx : x ∈ r.gate m.gap
  · exact ⟨fun _ e => g.demod_light hx e, fun _ e => g.demod_dlight hx e⟩
  · obtain ⟨e,d⟩ := g.hush hf ht hx
    exact ⟨Satin.zero.congr e, Satin.zero.congr d⟩

lemma calm [Focus.FadesAPI] {x} (hf : x ∈ r.f.field) (ht : x 0 ≤ stop) :
    Calm x m.light m.leak ∧ Calm x m.dlight m.dleak := by
  by_cases hx : x ∈ r.gate m.gap
  · have cd := g.tune.phase g.pos hx
    have cg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r.φ y :=
      mem_of_superset (g.gate_open.mem_nhds hx) fun y hy => (g.tune.phase g.pos hy).1
    constructor
    · exact {
        regular := fun _ hy => (g.jet_field hx hy).base
        fades := Focus.FadesAPI.nonstationary cg cd.2 (.refl _)
          (by filter_upwards [g.gate_open.mem_nhds hx] with _ hy _ hz using g.demod_light hy hz)
        quick := fun _ hy => g.leak hx hy
      }
    · exact {
        regular := fun _ hy => ((g.jet_field hx hy).tan.mono (by ugrow []))
        fades := Focus.FadesAPI.nonstationary cg cd.2
          ((Budget.PowClosed.const (m.cost+1)) K_poly)
          (by filter_upwards [g.gate_open.mem_nhds hx] with _ hy _ hz using g.demod_dlight hy hz)
        quick := fun _ hy => g.dleak hx hy
      }
  · obtain ⟨e,d⟩ := g.hush hf ht hx
    refine ⟨Calm.zero.congr e ?_, Calm.zero.congr d ?_⟩
    · simpa only [emit_nil] using! e.waves r.C.l
    · simpa only [emit_nil, add_zero] using!
        (d.waves r.C.l).add (e.waves (Test.dl r.τ m.dir.song))

theorem entry [Focus.FadesAPI] (p : r.C.Plan) (hs : p.s + p.δ ≤ stop) (hw : w ≤ p.width) :
    p.In 1 m.light m.leak ∧ p.In (K^(m.cost+1)) m.dlight m.dleak := by
  have hf {x} (hx : x ∈ p.source) : x ∈ r.f.field :=
    g.tune.firm.fleet.subset (subset_closure hx.1)
  have ht {x} (hx : x ∈ p.source) : x 0 ≤ stop := by linarith only [hs,(abs_lt.mp hx.2).2]
  refine ⟨⟨⟨fun _ hx => (g.calm (hf hx) (ht hx)).1.regular,
      fun _ hx => (g.calm (hf hx) (ht hx)).1.quick⟩,
      ⟨?_,fun _ hx => (g.satin (hf hx) (ht hx)).1⟩⟩,
    ⟨⟨fun _ hx => (g.calm (hf hx) (ht hx)).2.regular,
      fun _ hx => (g.calm (hf hx) (ht hx)).2.quick⟩,
      ⟨?_,fun _ hx => (g.satin (hf hx) (ht hx)).2⟩⟩⟩
  · filter_upwards [g.narrow g.narrowSeed] with i e x _ hn
    obtain ⟨l,hl,b⟩ := (e x).resolve_right (hn <| ·.light)
    exact ⟨l,hl,b.le.trans hw⟩
  · filter_upwards [g.narrow g.narrowSeed] with i e x _ hn
    obtain ⟨l,hl,b⟩ := (e x).resolve_right (hn <| ·.dlight)
    exact ⟨l,hl,b.le.trans hw⟩

end Ready
end Row
end Solo
end Generic.Waves

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
