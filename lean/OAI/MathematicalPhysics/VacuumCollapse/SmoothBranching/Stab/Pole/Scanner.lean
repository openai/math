module

public import OAI.MathematicalPhysics.VacuumCollapse.IVPoleIllumination
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.StampAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pencil
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Conversion.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.Complex.Schwarz
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Closing the pole test on a neighborhood

A scanner fixes the actuator/sensor pair, and how to read a metric
field and damping settings from spacetime. At an actual post-laser
site we transfer all the window estimates (using a slightly lower cut)
to it and deduce semisimplicity at a successful zero. For nearby
spacetimes we'll only need continuity of the pencil at the window
center, and ordinary spectral persistence.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-!
## Transfer of PBH control and responses to the ordinary wave problem
-/

section
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open Stabilization SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Cx FastInstances Weyl.Fast

variable [Tracks] [Cusp.Engine] {θ : Turf} {τ : Take θ}
  {x : Return SymIx} {r : ℝ} {z : ℂ}
  {d : ℕ} {a : Emitter d} {b : Receiver d}

/-- An ordinary wave problem tied to a take, with spectral control. -/
structure Transfer (τ : Take θ) (x : Return SymIx) (r : ℝ) : Prop
    extends Conversion.Matched τ x where
  basic : τ.Basic
  ready : τ.Ready
  frozen : x.Frozen r

namespace Transfer

section

variable [Stab.StateAPI] [Conversion.API] [PencilAPI]

/-- Border controllability gives ordinary PBH. -/
theorem pbh (h : Transfer τ x r) (hz : Real.exp x.rate ≤ ‖z‖)
    (hs : ∀ c w, Profile ⊤ (a.send τ.P z c w))
    (hb : τ.Border z a) :
    PBH x a z := by
  apply PencilAPI.pbh_test h.frozen hz
  intro n L hL y hy
  obtain ⟨e, he, f⟩ := Conversion.API.fault h.basic h.ready h.frozen.toBase
    h.toMatched hL hy θ.high
  obtain ⟨v, c, hv, hit⟩ := hb e he
  have hn : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hz)
  let u := a.send τ.P z c
  have hu : Cx.Twist τ.P z u := a.send_twist h.ready.pos hn c
  have ht : τ.Twists z (Cx.map Drive.accel u) :=
    Cx.ext fun w => by
      change Drive.shift τ.P 1 (Drive.accel (u w)) = Drive.accel (u (w * z))
      rw [Drive.shift_accel, Int.cast_one, one_mul, funext (hu w)]
  have hv' : (stGauge θ θ.bottom).cx.mem v := mem_st_down_cx hv h.ready.mid.1
  obtain ⟨y', hy', hL', w, hw, hw'⟩ :=
    f ht (fun _ => .zero) (hs c) hv' hit
  refine ⟨y', hy', hL', w, c, hw, ?_⟩
  rw [h.period]
  exact hw'

/-- Avoidance away from the window: apply the PBH argument with
zero actuator dimension. -/
theorem avoid [PinAPI] (h : Transfer τ x r) (hz : Real.exp x.rate ≤ ‖z‖)
    (hi : 1 ≤ ‖z‖) (far : sun τ.P / 8 ≤ ‖z - sun τ.P‖)
    (hs : τ.Shade d) :
    Green.Avoid (x.X 32) x.A z := by
  have hg := h.ready.unit.trans hi
  have hf : Real.exp (θ.frost * τ.P) < ‖z‖ :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr <|
      mul_lt_mul_of_pos_right h.ready.frost_gamma h.ready.pos) hg
  have hc := (PinAPI.controls_zero h.ready hf).mpr (hs z hg (fun _ => far))
  apply PencilAPI.unbordered h.frozen hz (a := default)
  apply h.pbh hz
  · intro c w
    have : c = 0 := Cx.ext fun _ => Subsingleton.elim ..
    rw [this, map_zero, Cx.zero_apply]
    exact ⟨contDiff_const, fun _ _ _ => rfl⟩
  · intro e he
    obtain ⟨v, p, hv, rfl, eq⟩ := hc e he
    refine ⟨v, 0, hv, ?_⟩
    rw [map_zero] at eq
    rw [map_zero, map_zero]
    exact eq

end

variable {q : Cx (Ground (Ten ℝ))} {s : Cx (Song θ)}

def field (s : Cx (Song θ)) := Cx.map Body.u (Cx.map Song.body s)

omit [Cusp.Engine] in
theorem twist (h : τ.Kite z q s) : Cx.Twist τ.P z (field s) := by
  intro w t
  have g := congrArg (fun a => (a w).u t) h.2.1
  change (s w).u (t + ((1 : ℤ) : ℝ) * τ.P) = _ at g
  rw [Int.cast_one, one_mul] at g
  exact g

omit [Cusp.Engine] in
theorem force (h : τ.Kite z q s) (w) : (s w).force = q w :=
  congrArg (fun a => (a w).force) h.1

theorem response [Conversion.API] (h : Transfer τ x r)
    (ha : a.Good) {c i} (hr : Read τ a b z i c s) :
    Responds x a z c (field s) ∧ Cx.map b.read (field s) = column i := by
  have f := hr.1.kite
  refine ⟨⟨h.period.symm ▸ twist f, fun w => ?_⟩, Cx.ext fun w => ?_⟩
  · rw [h.period, ← force f w]
    apply Conversion.API.song h.basic h.frozen.toBase h.toMatched (f.2.2 w)
    rw [force f w]
    exact fun t _ => (ha.send_profile h.ready.pos z c w).per t
  · change b.read (s w).u = _
    rw [hr.2 w, column, Cx.single_apply]
    funext j
    by_cases e : j = i <;> simp [e]

end Transfer

end

/-!
## Centering the pole

At a successful zero of our marker, the obstruction pencil has *zero
value*, *invertible derivative* at the sun. There are then no other
singularities inside the window. The argument is the Schwarz (Cauchy)
estimate applied to the error; no external parameter derivative is needed.
-/

section
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

namespace Centering

open scoped Cx FastInstances FastInstances.Normed

-- Stick to the probe real-action instance (rather than restricting complex scalars).

attribute [local instance 1002] Cx.instNormedSpaceReal
open Function Metric

section Schwarz

/- Schwarz perturbation argument. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Op" => E →L[ℂ] E

private theorem inj_near (A : Op) {c : ℂ} (h : ‖A - c • ContinuousLinearMap.id ℂ E‖ < ‖c‖) :
    Injective A := by
  refine (injective_iff_map_eq_zero A).mpr fun x hx => ?_
  by_contra ne
  have := ((A - c • ContinuousLinearMap.id ℂ E).le_opNorm x).trans_lt
    (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr ne))
  simp [hx, norm_smul] at this

private theorem simple {f : ℂ → Op} {s c : ℂ} {r M : ℝ}
    (hr : 0 < r) (hM : M / r < ‖c‖)
    (hf : ∀ z ∈ ball s r, DifferentiableAt ℂ f z)
    (hz : f s = 0)
    (he : ∀ z ∈ ball s r, ‖f z - (z-s) • (c • ContinuousLinearMap.id ℂ E)‖ ≤ M) :
    Injective ⇑(deriv f s) ∧ (∀ z ∈ ball s r, z ≠ s → Injective ⇑(f z)) := by
  let k := c • ContinuousLinearMap.id ℂ E
  let g z := f z - (z-s) • k
  have hg z (h : z ∈ ball s r) : HasDerivAt g (deriv f z - k) z := by
    have hd := ((hasDerivAt_id' z).sub_const s).smul_const k
    rw [one_smul] at hd
    exact (hf z h).hasDerivAt.sub hd
  have hd : DifferentiableOn ℂ g (ball s r) :=
    fun z h => (hg z h).differentiableAt.differentiableWithinAt
  have zero : g s = 0 := by simp [g, hz]
  have maps : Set.MapsTo g (ball s r) (closedBall (g s) M) := by
    intro z h
    rw [zero, mem_closedBall, dist_zero_right]
    exact he z h
  constructor
  · have b := Complex.norm_deriv_le_div_of_mapsTo_ball hd maps hr
    rw [(hg s (mem_ball_self hr)).deriv] at b
    exact inj_near _ (b.trans_lt hM)
  · intro z h hn
    have b := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd maps h
    rw [zero, dist_zero_right] at b
    apply inj_near _ (c := (z-s) * c)
    rw [mul_smul, norm_mul, ← dist_eq_norm_sub z s, mul_comm _ ‖c‖]
    exact b.trans_lt (mul_lt_mul_of_pos_right hM (dist_pos.mpr hn))

end Schwarz

variable {d : ℕ}

local notation "V'" => Cx (V d)
local notation "Op" => V' →L[ℂ] V'

/-- Model pencil without the additive gain offset. -/
def model (P : ℝ) (z : ℂ) : Op :=
  (z - sun P) • ((sun P : ℂ)⁻¹ • ContinuousLinearMap.id ℂ V')

private theorem win {P : ℝ} {z : ℂ} (h : z ∈ ball (sun P : ℂ) (sun P / 4)) :
    Window P z :=
  (dist_eq_norm_sub z _ ▸ (mem_ball.mp h).le : ‖z - _‖ ≤ _)

/-- Cauchy/Schwarz conclusion at a successful zero. -/
theorem pole {P : ℝ} {f : ℂ → Op}
    (he : ∀ z, Window P z → ‖f z - model P z‖ < 1/8)
    (hf : ∀ z, Window P z → DifferentiableAt ℂ f z)
    (hz : f (sun P) = 0) :
    Injective ⇑(deriv f (sun P)) ∧
      (∀ z : ℂ, ‖z - sun P‖ < sun P / 4 → z ≠ sun P → Injective ⇑(f z)) := by
  have hp : 0 < sun P := Real.exp_pos _
  have hM : (1 / 8) / (sun P / 4) < ‖(sun P : ℂ)⁻¹‖ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, div_div_eq_mul_div, ← one_div]
    exact (div_lt_div_iff_of_pos_right hp).mpr (by norm_num)
  simp_rw [← dist_eq_norm_sub, ← mem_ball]
  exact simple (by positivity) hM (fun _ h => hf _ (win h)) hz
    (fun _ h => (he _ (win h)).le)

private theorem sun_ne (P : ℝ) : (sun P : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

private theorem ideal_eq (P ε : ℝ) (z : ℂ) (x : Mat d) (i : Fin d) :
    ideal P ε z x i =
      model P z (column i) + ε • Cx.single (fun j => x j i) := by
  rw [model, ← mul_smul (z - sun P) (sun P : ℂ)⁻¹ (ContinuousLinearMap.id ℂ V'),
      sub_mul, mul_inv_cancel₀ (sun_ne P), ← div_eq_mul_inv]
  rfl

private theorem small {d ε : ℝ} (hd : 0 ≤ d) (hp : 0 < ε)
    (he : ε < 1 / (10000 * (d+1))) :
    d * (2 * (ε/4 + ε)) < 1/8 := by
  have := (lt_div_iff₀ (by positivity)).mp he
  linarith

/-- Column-wise approximation from an actual gain yields
the desired open error inequality for the Cauchy argument. -/
theorem approx {P ε : ℝ} {z : ℂ} {x : Mat d} (hx : ‖x‖ ≤ 1)
    (hp : 0 < ε) (he : ε < 1 / (10000 * ((d:ℝ)+1))) {A : Op}
    (h : ∀ i, ‖A (column i) - ideal P ε z x i‖ ≤ ε/4) :
    ‖A - model P z‖ < 1/8 := by
  refine lt_of_le_of_lt (op_norm_le_column (by positivity) ?_)
    (small (Nat.cast_nonneg _) hp he)
  intro i
  rw [sub_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h i) ?_)
  rw [ideal_eq, add_sub_cancel_left, ← map_smul, Cx.norm_single,
    norm_smul, Real.norm_of_nonneg hp.le]
  refine mul_le_of_le_one_right hp.le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_)
  exact fun j => (norm_le_pi_norm (x j) i).trans ((norm_le_pi_norm x j).trans hx)

/-- Real obstruction matrix normalized by the small gain scale. -/
def marker (ε : ℝ) (A : Op) : Mat d :=
  fun j i => (A (column i)).re j / ε

private theorem re_continuous : Continuous (fun x : V' => x.re) := by
  refine LipschitzWith.continuous (K := 1) ?_
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm_sub, dist_eq_norm_sub]
  exact Cx.norm_re_le (x-y)

theorem marker_continuous (ε : ℝ) : Continuous (marker (d := d) ε) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  apply Continuous.div_const
  exact (continuous_apply j).comp
    (re_continuous.comp (continuous_id.clm_apply continuous_const))

theorem marker_zero {ε : ℝ} (hp : 0 < ε) {A : Op}
    (hr : ∀ v, (A (Cx.single v)).im = 0)
    (hz : marker ε A = 0) :
    A = 0 := by
  have ha i : A (column i) = 0 := by
    refine Cx.ext_pair ?_ (hr _)
    funext j
    exact (div_eq_zero_iff.mp (congrFun (congrFun hz j) i)).resolve_right hp.ne'
  apply ContinuousLinearMap.ext
  intro x
  rw [← sum_column x]
  simp only [map_sum, map_smul, ha, zero_apply]

theorem marker_near {P ε : ℝ} (hp : 0 < ε) {A : Op} {x : Mat d}
    (h : ∀ i, ‖A (column i) - ideal P ε (sun P) x i‖ ≤ ε/4) :
    ‖marker ε A - x‖ ≤ 1/2 := by
  simp_rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  intro j i
  have hri := Cx.norm_re_le (A (column i) - ideal P ε (sun P) x i)
  have := (norm_le_pi_norm _ j).trans (hri.trans (h i))
  simp only [ideal, div_self (sun_ne P), sub_self, zero_smul, zero_add, Cx.re,
    Cx.sub_apply, Cx.real_smul_apply, Cx.single_apply, Complex.one_re, one_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [Pi.sub_apply, Pi.sub_apply, marker, div_sub' hp.ne',
    norm_div, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
  exact this.trans (by linarith only [hp])

end Centering

end

/-! ## Scanning actual and nearby stations -/

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization Cyl
open scoped Topology Cx FastInstances

local notation "U" => Ground (Ten ℝ)

@[expose] public section

structure Scanner (d : ℕ) where
  p : ℕ
  γ : ℕ
  setup : Fabric → Setup
  u : Fabric → U
  a : Emitter d
  b : Receiver d

namespace Scanner

variable {d : ℕ} (c : Scanner d)

abbrev P := Cyl.shift c.p

abbrev ret (g : Fabric) (β : ℝ) : Return SymIx :=
  West.ret c.γ c.P β (c.setup g) (c.u g)

abbrev x (g : Fabric) : Return SymIx := c.ret g West.cut

abbrev coarse (θ : Turf) : Gauge Fabric := Cyl.Cyc.gauge c.p (90 * θ.S / 100)

structure Valid (θ : Turf) (g : Fabric) : Prop
    extends West.Stable θ c.γ c.P 600000 (c.setup g) (c.u g) where
  send : c.a.Good
  recv : c.b.Good
  all : Ready c.γ univ (c.u g)
  gauge : (c.setup g).shrink.C (c.u g) = 0
  same (z) : sp z ∈ ki → gi g z = Reduced.decode ((c.u g).uncurry z)
  close {f : Hy Fabric} : Near ((c.coarse θ).around g) f →
    West.Close c.P 600000 (c.setup g) (c.u g) (c.setup f) (c.u f)

/-- Actual station consistent with a stamp. -/
structure Actual [Tracks] [Cusp.Engine] {θ : Turf}
    (φ : Cal.Farm) (s : Cal.Shell) (τ : Take θ) (y : Mat d) : Prop where
  good : c.Valid θ s.g
  near : ∀ᶠ g in (c.coarse θ).around s.g, c.Valid θ g
  disk : y ∈ disk
  basic : τ.Basic
  ready : τ.Ready
  field (t) : EqOn (c.u s.g t) (τ.u t) ki
  inside : ∀ z ∈ (c.setup s.g).locus, s.sheet.gap z < 0
  matched : Conversion.Matched τ (c.x s.g)
  stamp : Stamp φ s τ c.a c.b y

end Scanner
end

namespace Scanner
open scoped Ultra.UPar

open scoped FastInstances.Normed
attribute [local instance 1002] Cx.instNormedSpaceReal

variable {d : ℕ} {θ : Turf}
variable (c : Scanner d)

local notation "s₀" => (sun c.P : ℂ)
local notation "r₀" => Machine.threshold

abbrev pencil (g : Fabric) := D (c.x g) c.a c.b

/-- The shrink marker, a matrix-valued real function continuous
on a spacetime neighborhood of each actual station. -/
public def G (g : Fabric) : Mat d := Centering.marker c.a.eps (c.pencil g s₀)

variable {c} {g : Fabric}

private theorem level : r₀ + 20 ≤ ((600000 : ℕ) : ℝ) := by norm_num [Machine.threshold]

private theorem low : 1.1 ≤ West.cut := by norm_num [West.cut]

namespace Valid

theorem above (h : c.Valid θ g) :
    Real.exp (c.x g).rate < ‖s₀‖ := by
  rw [Window.norm_sun, sun, Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_right (by norm_num [West.cut] : West.cut < 2) (zero_lt_one.trans_le h.one)

variable [West.BaseAPI]

theorem frozen (h : c.Valid θ g) {β} (hβ : 1.1 ≤ β) :
    (c.ret g β).Frozen r₀ :=
  h.toBase.frozen le_rfl level (le_trans (by
    rw [← le_sub_iff_add_le', div_mul_eq_mul_div, div_le_iff₀ (by upar at h.valid.tower)]
    unfold Machine.threshold
    upar at h.valid.tower) hβ)

theorem limit (h : c.Valid θ g) {f : Hy Fabric}
    (hf : Near ((c.coarse θ).around g) f) :
    (c.x g).Limit r₀ (c.x f) := h.toBase.limit (h.close hf) _ le_rfl level

theorem prep (h : c.Valid θ g) {β} (hβ : 1.1 ≤ β)
    {z : ℂ} (hz : Real.exp (c.ret g β).rate ≤ ‖z‖) :
    Prepared (c.ret g β) r₀ c.a c.b z :=
  ⟨h.frozen hβ, h.send, fun _ _ _ e => e.elim, h.recv, hz⟩

end Valid

/-- Valid and regular at the sun. -/
structure Vital (c : Scanner d) (θ : Turf) (g : Fabric) : Prop extends c.Valid θ g where
  reg : Regular (c.x g) c.a c.b (sun c.P)

public theorem around_countable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (h : p.Valid) (x : E) :
    (p.around x).IsCountablyGenerated := by
  apply HasBasis.isCountablyGenerated (p := fun q : ℚ => 0 < (q:ℝ))
    (s := fun q => {y | p (y-x) q})
  refine (h.around_basis x).to_hasBasis' ?_ (fun _ hq => h.around_ball hq)
  intro r hr
  obtain ⟨q, hq, lt⟩ := exists_rat_btwn hr
  exact ⟨q, hq, fun _ hy => h.mono hy lt.le⟩

private theorem cg (c : Scanner d) (θ : Turf) (g : Fabric) :
    ((c.coarse θ).around g).IsCountablyGenerated :=
  around_countable (Cyc.valid ..) g

variable [West.BaseAPI] [PencilAPI]

namespace Vital

theorem facts (h : c.Vital θ g) : RegularFacts (c.x g) r₀ c.a c.b s₀ :=
  (h.prep low h.above.le).facts h.reg

theorem zero (h : c.Vital θ g) (hz : c.G g = 0) : c.pencil g s₀ = 0 :=
  Centering.marker_zero h.send.eps_pos (h.facts.D_real (by simp)) hz

theorem persist (h : c.Vital θ g) :
    ∀ᶠ f in (c.coarse θ).around g, c.Valid θ f → c.Vital θ f := by
  have := cg c θ g
  refine eventually_iff_near.mpr fun f hf => ?_
  exact (h.facts.persist (h.limit hf) (.const _)).1.mono fun hr hv => ⟨hv, hr⟩

theorem continuous (h : c.Vital θ g) :
    Tendsto c.G ((c.coarse θ).around g) (𝓝 (c.G g)) := by
  have := cg c θ g
  change Tendsto (fun f => Centering.marker c.a.eps (c.pencil f s₀)) _ _
  refine (Centering.marker_continuous _).continuousAt.tendsto.comp ?_
  refine tendsto_iff_near.mpr fun f hf => ?_
  have := (h.facts.persist (h.limit hf) (.const _)).2
  apply near_nhds_iff.mpr
  simp only [dist_eq_norm_sub]
  exact little_one_iff.mp this

end Vital

abbrev witness (c : Scanner d) (g : Fabric) (R : West.Reader d) : West.Witness d :=
  ⟨c.γ, c.setup g, c.u g, R⟩

def Success (c : Scanner d) (θ : Turf) (g : Fabric) : Prop :=
  ∃ R, (c.witness g R).Perfect θ c.P g ∧ ∀ v, c.b.read ((c.x g).mode R v) = v

namespace Vital

/-- Two paths to success, used on the original disk and nearby respectively. -/
theorem success (h : c.Vital θ g) (hz : c.G g = 0)
    (also :
      (Function.Injective ⇑(deriv (c.pencil g) s₀) ∧
        ∀ z, Real.exp (c.x g).rate ≤ ‖z‖ → z ≠ s₀ →
          Green.Avoid ((c.x g).X 32) (c.x g).A z) ∨
      ((c.x g).gap ∧ ∃ R : West.Reader d, (c.x g).Reads R)) :
    c.Success θ g := by
  obtain ⟨gap, _, R, reads, act, sense⟩ :=
    h.facts.semi (by simp) h.above (h.zero hz) also
  exact ⟨R, ⟨h.toStable, h.all, h.gauge, h.same, gap, reads, act⟩, sense⟩

/-- While the actual success proof will use window estimates, those
don't need to be transferred to neighbors: spectral continuation of
a fixed-rank space now suffices. -/
theorem success_near [Return.API] (h : c.Vital θ g)
    (hs : c.G g = 0 → c.Success θ g) :
    ∀ᶠ f in (c.coarse θ).around g, c.Vital θ f → c.G f = 0 → c.Success θ f := by
  by_cases hz : c.G g = 0
  · obtain ⟨R, hp, _⟩ := hs hz
    have split := (h.frozen low).spectral.atGap hp.gap
    have := cg c θ g
    refine eventually_iff_near.mpr fun f hf => ?_
    have lim := h.limit hf
    have hg := (split.nearby lim).gap
    have hr := (split.frame_nearby hp.reads lim).reads
    exact (hg.and hr).mono fun p hf' e => hf'.success e (.inr ⟨p.1, R, p.2⟩)
  · exact (h.continuous.eventually (eventually_ne_nhds hz)).mono fun _ ne _ e => (ne e).elim

end Vital

namespace Actual

variable [Tracks] [Cusp.Engine] {φ : Cal.Farm} {s : Cal.Shell} {τ : Take θ} {y : Mat d}

omit [PencilAPI] in
/-- On the window, work at the lower cut to guarantee applicability
of the pencil arguments. The response operator itself is cut-independent. -/
theorem transfer (h : c.Actual φ s τ y) {β} (hβ : 1.1 ≤ β) :
    Transfer τ (c.ret s.g β) r₀ :=
  ⟨⟨h.matched.shop, h.matched.period, h.matched.raw⟩, h.basic, h.ready, h.good.frozen hβ⟩

omit [West.BaseAPI] [PencilAPI] in
theorem period (h : c.Actual φ s τ y) : τ.P = c.P := h.matched.period.symm

variable [Conversion.API] [Stab.StateAPI] {z : ℂ}

theorem window (h : c.Actual φ s τ y) (hz : Window c.P z) :
    Regular (c.ret s.g 1.1) c.a c.b z ∧
    RegularFacts (c.ret s.g 1.1) r₀ c.a c.b z ∧
    ∀ i, ‖c.pencil s.g z (column i) - ideal c.P c.a.eps z y i‖ ≤ c.a.eps / 4 := by
  have prep := h.good.prep le_rfl (hz.norm_high h.good.one).le
  have t := h.transfer le_rfl
  have hw : Window τ.P z := h.period.symm ▸ hz
  have pbh := t.pbh prep.above (prep.actor.send_profile t.ready.pos z)
    (h.stamp.border z hw)
  choose k s' hr he using h.stamp.read z hw
  have resp i := t.response prep.actor (hr i)
  have reg := prep.regular pbh fun i => ⟨_, _, resp i⟩
  have facts := prep.facts reg
  refine ⟨reg, facts, fun i => ?_⟩
  have e : c.pencil s.g z (column i) = k i := by
    rw [← (resp i).2]
    exact facts.D_eq (resp i).1
  rw [e, ← h.period]
  exact he i

theorem vital (h : c.Actual φ s τ y) : c.Vital θ s.g :=
  ⟨h.good, (h.window (.center _)).1⟩

public theorem close (h : c.Actual φ s τ y) : ‖c.G s.g - y‖ ≤ 1/2 :=
  Centering.marker_near h.good.send.eps_pos (h.window (.center _)).2.2

variable [PinAPI]

theorem success (h : c.Actual φ s τ y) (h0 : c.G s.g = 0) :
    c.Success θ s.g := by
  have hy : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp h.disk
  -- Cauchy estimate gives the simple, isolated matrix zero.
  obtain ⟨inj, avoid⟩ := Centering.pole (P := c.P)
    (fun _ hz => Centering.approx hy h.good.send.eps_pos h.good.send.eps_small (h.window hz).2.2)
    (fun _ hz => (h.window hz).2.1.diff)
    (h.vital.zero h0)
  -- Activate the semisimplicity criterion. Away from the window,
  -- avoidance came from the full-power pinned exclusion.
  refine h.vital.success h0 (.inl ⟨inj, fun z hz ne => ?_⟩)
  by_cases far : sun c.P / 8 ≤ ‖z - s₀‖
  · have pos : 0 ≤ (c.x s.g).rate :=
      mul_nonneg (by norm_num [West.cut] : 0 ≤ West.cut) (zero_le_one.trans h.good.one)
    exact (h.transfer low).avoid hz ((Real.one_le_exp pos).trans hz)
      (h.period.symm ▸ far) h.stamp.shade
  · have lt : ‖z - s₀‖ < sun c.P / 4 :=
      lt_of_not_ge fun ge => far ((by linarith only [Window.sun_pos c.P] :
        sun c.P / 8 ≤ sun c.P / 4).trans ge)
    exact (h.window lt.le).2.1.avoid (avoid z lt ne)

variable [Return.API]

public theorem vicinity (h : c.Actual φ s τ y) :
    ∀ᶠ g in (c.coarse θ).around s.g, Tendsto c.G ((c.coarse θ).around g) (𝓝 (c.G g)) ∧
      (c.G g = 0 → ∃ w : West.Witness d, w.Perfect θ c.P g) :=
  ((h.near.mp h.vital.persist).and (h.vital.success_near h.success)).mono fun _ p =>
    ⟨p.1.continuous, fun z => let ⟨_, hp, _⟩ := p.2 p.1 z; ⟨_, hp⟩⟩

end Actual

/-! ## Illumination -/

def beam (c : Scanner d) (g : Fabric) (R : West.Reader d) : West.Beam d :=
  ⟨c.witness g R, c.a.sendReal c.P (sun c.P)⟩

variable {R : West.Reader d}

theorem Vital.beam_valid (h : c.Vital θ g) (hp : (c.witness g R).Perfect θ c.P g) :
    (c.beam g R).Valid θ c.P g := by
  have pos := zero_lt_one.trans_le h.one
  refine ⟨hp, fun v => h.send.send_profile pos _ _ _, ?_, ?_⟩
  · intro v t
    have ne : s₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (Window.sun_pos _).ne'
    have := c.a.send_twist pos ne (Cx.single v) 1 t
    rw [one_mul, Emitter.send_real _ _ _ _ s₀, Cx.single_apply, Complex.ofReal_re] at this
    exact this
  · intro y hy
    have valid : ((c.x g).X 32).Valid := Shop.state_valid
    have hym : ((c.x g).X 32).cx.mem (Cx.single y) := by
      simpa [valid.cx_mem] using! And.intro hy valid.zero_mem
    obtain ⟨v, k, hv, eq⟩ := h.facts.pbh _ hym
    refine ⟨v 1, k 1, (valid.cx_mem.mp hv).1, sub_eq_iff_eq_add'.mpr ?_⟩
    have e := congrArg (fun w => w 1) eq
    simp only [Cx.sub_apply, Cx.add_apply, Cx.smul_apply, Cx.map_apply, Cx.single_apply,
      one_mul, Complex.one_re, one_smul, Emitter.send_real] at e
    rw [← map_smul, Complex.real_smul, mul_one]
    exact e

omit [PencilAPI] in
theorem Vital.mode [Return.API] (h : c.Vital θ g)
    (hp : (c.witness g R).Perfect θ c.P g) (v) :
    Responds (c.x g) c.a s₀ 0 (Cx.single ((c.x g).mode R v)) := by
  have f := ((h.frozen low).spectral.atGap hp.gap).frame hp.reads
  constructor
  · intro w t
    have act : (c.x g).action R v = sun c.P • v := hp.action v
    rw [Cx.single_apply, Cx.single_apply, Pi.smul_apply, f.mode_twists, act, map_smul,
      Pi.smul_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, mul_smul]
    rfl
  · intro w a b lt
    rw [map_zero, Cx.zero_apply, Cx.single_apply]
    have := (f.mode_global v a b lt).smul w.re
    rw [smul_zero] at this
    exact this.of_le (by norm_num [Machine.threshold])

namespace Actual

variable [Tracks] [Cusp.Engine] {φ : Cal.Farm} {s : Cal.Shell} {τ : Take θ} {y : Mat d}

omit [West.BaseAPI] [PencilAPI] in
/-- The tester against waves also tests all playable sources. -/
theorem tested [LawAPI] (h : c.Actual φ s τ y)
    {w} (ht : (c.beam s.g R).Tester c.P w) : Tested τ c.a w where
  profile i := by
    refine ⟨contDiff_iff_contDiffAt.mpr ?_, fun t => ht.per i t trivial⟩
    intro z
    simpa using ht.cd i (z 0) trivial (sp z)
  twist i t := by rw [h.period]; exact ht.twist i t
  reply {f k song} hf hs i := by
    rw [h.period]
    have tune := (hs.2.2 1).tune h.basic
    refine ht.response (tune.smooth.of_le (by unfold Turf.xt; upar at h.good.valid.tower)) tune.per ?_
      (fun _ _ _ => hf.cd.contDiffAt) (fun t _ => hf.per t) (fun t => ?_) i
    · intro t
      rw [← h.period]
      change Transfer.field song 1 (t + τ.P) = sun τ.P • Transfer.field song 1 t
      rw [Transfer.twist hs, one_mul, ← Pi.smul_apply, ← map_smul, Complex.real_smul, mul_one]
    · have e := tune.eqn t trivial
      rw [Transfer.force hs, Cx.add_apply, Emitter.send_real, h.period] at e
      exact (h.matched.raw _ t).trans e

variable [Conversion.API] [Stab.StateAPI] [Return.API] [PinAPI] [LawAPI]

public theorem lights (h : c.Actual φ s τ y) (hz : c.G s.g = 0) :
    ∃ b : West.Beam d, b.Valid θ c.P s.g ∧ b.Lights φ s c.P := by
  obtain ⟨R, hp, sense⟩ := h.success hz
  refine ⟨_, h.vital.beam_valid hp, h.inside, fun w ht =>
    h.stamp.glow _ _ _ h.field ?_ (h.tested ht)⟩
  intro i k song hr
  -- The i-th twisted response column must be the normalized mode.
  -- Indeed the actuator coefficients vanish and readings agree.
  let v : V d := Pi.single i 1
  let u := (c.x s.g).mode R v
  have eu : Cx.map c.b.read (Cx.single u) = column i :=
    Cx.ext fun _ => by
      unfold u
      rw [Cx.map_apply, Cx.single_apply, map_smul, sense]
      rw [column, Cx.single_apply]
  rw [h.period] at hr
  obtain ⟨resp, eq⟩ := (h.transfer low).response h.good.send hr
  have : k = 0 := by
    have zero : D (c.x s.g) c.a c.b s₀ = 0 := h.vital.zero hz
    rw [← h.vital.facts.D_eq resp, zero, zero_apply]
  subst k
  have e : u = (song 1).u := by
    have g := h.vital.facts.unique (h.vital.mode hp v) resp (eu.trans eq.symm)
    change _ = Transfer.field song 1
    rw [← g, Cx.single_apply, Complex.one_re, one_smul]
  intro t
  rw [← e]
  intro _ _; rfl

end Actual

end Scanner

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole
