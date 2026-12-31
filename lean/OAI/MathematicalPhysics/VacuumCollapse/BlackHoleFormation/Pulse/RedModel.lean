module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.AP
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.SolveSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemLinear
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSch
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinAngle
import all Mathlib.Basic.Complex.Basic
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemCalc
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSchExact
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz.Identities

/-!
# Redshift coordinates and model

* More on affine gauges: equivariance and speeds
* The adapted coordinates
* Exact AP solution in these coordinates, including at the horizon
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

noncomputable section
open scoped AP.CR AP.Reg

section
namespace AP.Gauge
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate ContDiff

/-! ## Affine gauge operations for redshift -/

namespace Slot
open SmoothBranching

/-! ### Equivariance -/

section
variable (k : ℤ) (d : ℂ) (u v : Row) (r : ℝ)

private lemma turn_add :
    turn k d (u + v) = turn k d u + turn k d v :=
  funext fun _ => mul_add ..

private lemma turn_sub :
    turn k d (u - v) = turn k d u - turn k d v :=
  funext fun _ => mul_sub ..

private lemma turn_smul :
    turn k d (r • u) = r • turn k d u :=
  funext fun i => mul_smul_comm r (rot d ^ (k + wt i)) (u i)

private lemma turn_y : turn 0 d (y r) = y r := by
  funext i
  cases i using quadCases <;> simp [turn]

private lemma turn_rc : turn 0 d (rc u) = rc (turn 0 d u) := by
  funext i
  simp [turn, rc, wt_flip, conj_rot]

private lemma turn_pull (g : Slot) :
    turn k d (g.pull u) = g.pull (turn k d u) := by
  funext i
  cases i using quadCases <;> simp only [turn, pull_0, pull_1, pull_2, pull_3,
    wt_0, wt_3, mul_add, mul_smul_comm]

end

public lemma act_turn (g : Slot) (d : ℂ) (s : State) :
    g.act (s.turn d) = (g.act s).turn d := by
  have A (t : State) : (t.turn d).a = turn 0 d t.a := funext (State.turn_a d t)
  have B (t : State) : (t.turn d).b = turn 1 d t.b := funext (State.turn_b d t)
  have C (t : State) : (t.turn d).c = turn (-1) d t.c := funext (State.turn_c d t)
  have T (t : State) : (t.turn d).t = turn 1 d t.t := funext (State.turn_t d t)
  have Q (t : State) : (t.turn d).q = turn 0 d t.q := funext (State.turn_q d t)
  apply State.ext_ψ
  · apply Conn.ext <;>
      simp only [State.conn_a, State.conn_b, State.conn_c, State.conn_t, State.conn_q,
        A, B, C, T, Q, act_a, act_b, act_c, act_t, act_q,
        turn_add, turn_sub, turn_rc, turn_smul, turn_y, turn_pull]
  · intro j _
    rw [State.turn_ψ, act_ψ, act_ψ, State.turn_ψ, mul_smul_comm]

/-! ### Smooth dependence -/

public lemma act_cd {k : ℕ∞ω} {z : Slot × State} (h : z.1.Valid) :
    ContDiffAt ℝ k (fun p : Slot × State => p.1.act p.2) z := by
  unfold act pull weight β γ σ x r b da db τ a
  ap_reg
  · exact h.b.ne'
  · exact h.x.ne'

/-! ### Characteristic speeds -/

open Edge

variable (e : ℝ) (u : Q)

attribute [local irreducible] dyad State.Y State.Z act

private lemma cov_eq {g : Slot} (h : g.Valid) (p : V 3) :
    cov e g.r u (g.b • p) 0 =
    g.b • g.pull (cov e g.x u p 0) + y (g.da + g.db * g.x) := by
  unfold cov
  rw [dyad_smul]
  apring [h.relations]

private lemma speed₀ (L : ℝ) (s : State) (r : ℝ) (hr : r ≠ 0) :
    speed 0 L s r 0 0 = -(r ^ 2) * s.speed r⁻¹ L := by
  apring [mul_inv_cancel₀ hr]

section
attribute [local irreducible] pair y cov

private lemma pair_y (w d : ℝ) (s : State) {l} (hg : s.Good w l) :
    l * (pair (y d) (s.Y w l)).re = d := by
  rw [pair_y_left, State.Y_0, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_left_comm,
    mul_inv_cancel₀ hg.1.ne', mul_one]

/-- Outgoing graph equation in affine radius. -/
public lemma Valid.speed {g : Slot} (h : g.Valid)
    {s : State} {l} (hg : s.Good g.x⁻¹ l) (p : V 3) :
    speed e (g.lapse l) (g.act s) g.r u (g.b • p) =
      g.da + g.db * g.x + g.b * g.τ * speed e l s g.x u p := by
  unfold Edge.speed
  dsimp only
  rw [cov_eq e u h, pair_add_left, pair_add_left,
    pair_real_smul_left, pair_real_smul_left, h.pair_Y _ hg, h.pair_Z _ hg,
    State.pair_y_Z, add_zero, Complex.add_re, mul_add, mul_add,
    pair_y _ _ _ ((h.good_iff ..).mpr hg)]
  apring [h.relations]

end

/-- Outflow-test speed. -/
public lemma Valid.state_speed {g : Slot} (h : g.Valid)
    {s : State} {l} (hg : s.Good g.x⁻¹ l) :
    -(g.r ^ 2) * (g.act s).speed g.r⁻¹ (g.lapse l) =
      g.da + g.db * g.x + g.b * g.τ * (-(g.x ^ 2) * s.speed g.x⁻¹ l) := by
  simpa only [smul_zero, speed₀ _ _ _ h.r.ne', speed₀ _ _ _ h.x.ne']
    using h.speed 0 0 hg 0

end Slot

end AP.Gauge
end

namespace Redshift
open AP.Extensions
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ContDiff
open Filter Set Topology AP AP.Gauge

/-! ## Redshift coordinates

Before the (much shorter) steering pulses we use a slab of potentially
very long advanced-time duration T. We will not bound the AP evolution
in the original coordinates uniformly in T; in fact some fields may
grow unbounded as T tends to infinity.

Instead cover a central region by adapted coordinates: write

  V = exp ((v-T)/(4m)),  r = 2m - V * (3-x).

Here x is another affine radius. Use V itself, or an affine rescaling
t of V, as adapted time. Both gauges use AP depth equal to inverse
affine radius on each ingoing null slice. For the model Schwarzschild
black hole, outgoing characteristics preserve
`(3-x) exp(-V (3-x)/(2m))`. The coordinate x, not that conserved
quantity, is important: it lets us use the AP system in a single
uniform box, including across the model horizons.

A patch has two parameters: mass m, and value b of V at adapted time
t=0. We always normalize V=1 at t=1.

We mainly use the gauge transformation **from** adapted coordinates
**to** the regular slab coordinates (v,w), where w=1/r. -/

@[expose] public section

/-- Value of V as a function of the original coordinates. -/
def rise (m T v : ℝ) : ℝ := Real.exp ((v - T) / (4 * m))

lemma rise_pos (m T v) : 0 < rise m T v := Real.exp_pos _

lemma rise_end (m T) : rise m T T = 1 := by simp [rise]

lemma rise_deriv (m T v) :
    HasDerivAt (rise m T) (rise m T v / (4 * m)) v := by
  rw [← mul_one_div]
  exact (((hasDerivAt_id' v).sub_const T).div_const (4 * m)).exp

lemma rise_mono {m : ℝ} (hm : 0 < m) (T : ℝ) : StrictMono (rise m T) :=
  fun _ _ h => Real.exp_lt_exp.mpr
    ((div_lt_div_iff_of_pos_right (mul_pos (by norm_num) hm)).mpr
      (sub_lt_sub_right h T))

abbrev Patch := ℝ × ℝ

namespace Patch
variable (P : Patch)

def m : ℝ := P.1
def b : ℝ := P.2
def d := 1 - P.b
def V (t : ℝ) := P.b + P.d * t
def lapse := 4 * P.m * P.d

/-- Ordinary affine radius at adapted time t and radius x. -/
def radius (t x : ℝ) := 2 * P.m - P.V t * (3 - x)

def clock (T : ℝ) : Clock where
  T v := (rise P.m T v - P.b) / P.d
  τ v := rise P.m T v / P.lapse
  a v := 2 * P.m - 3 * rise P.m T v
  da v := -(3 * (rise P.m T v / (4 * P.m)))
  b := rise P.m T
  db v := rise P.m T v / (4 * P.m)

structure Ok : Prop where
  m : 0 < P.m
  d : 0 < P.d

@[simp] lemma V_one : P.V 1 = 1 := by simp [V, d]

lemma clock_zero {T} (hb : rise P.m T 0 = P.b) : (P.clock T).T 0 = 0 := by
  simp [clock, hb]

variable (T v : ℝ)

lemma clock_b : (P.clock T).b v = rise P.m T v := rfl

lemma da : HasDerivAt (P.clock T).a ((P.clock T).da v) v :=
  ((rise_deriv _ _ _).const_mul 3).const_sub _

lemma db : HasDerivAt (P.clock T).b ((P.clock T).db v) v := rise_deriv ..

lemma dt : HasDerivAt (P.clock T).T ((P.clock T).τ v) v := by
  change HasDerivAt _ (rise P.m T v / (4 * P.m * P.d)) _
  rw [← div_div]
  exact ((rise_deriv _ _ _).sub_const _).div_const _

namespace Ok
open scoped SmoothBranching.VRing
variable {P} (h : P.Ok)
include h

lemma lapse : 0 < P.lapse := mul_pos (mul_pos (by norm_num) h.m) h.d

lemma V_clock : P.V ((P.clock T).T v) = rise P.m T v := by
  unfold V clock
  dsimp only
  rw [mul_div_cancel₀ _ h.d.ne', add_sub_cancel]

lemma clock_end : (P.clock T).T T = 1 := by
  rw [clock]
  dsimp only
  rw [rise_end]
  exact div_self h.d.ne'

lemma τ_pos : 0 < (P.clock T).τ v := div_pos (rise_pos ..) h.lapse

lemma time_mono : StrictMono (P.clock T).T :=
  fun _ _ hxy => (div_lt_div_iff_of_pos_right h.d).mpr (sub_lt_sub_right (rise_mono h.m T hxy) _)

lemma radius_eq (x : ℝ) : P.radius ((P.clock T).T v) x =
    (P.clock T).a v + (P.clock T).b v * x := by
  rw [radius, h.V_clock]; vring

lemma radius_mono : StrictMono (P.radius ((P.clock T).T v)) := by
  intro x y hxy
  rw [h.radius_eq, h.radius_eq]
  exact add_lt_add_right (mul_lt_mul_of_pos_left hxy (rise_pos _ _ _)) _

lemma radius_old (p : Pt) :
    P.radius ((P.clock T).T p.v) ((P.clock T).old p) = p.w⁻¹ := by
  rw [h.radius_eq, Clock.old, clock_b, mul_div_cancel₀ _ (rise_pos ..).ne', add_sub_cancel]

lemma regular {p : Pt} (hp : 0 < p.w) (hx : 0 < (P.clock T).old p) :
    (P.clock T).Regular p := by
  have d := (rise_deriv P.m T p.v).differentiableAt
  have db := d.div_const (4 * P.m)
  exact {
    w := hp
    old := hx
    τ := h.τ_pos _ _
    b := rise_pos ..
    dT := P.dt _ _
    da := P.da _ _
    db := P.db _ _
    dτ := d.div_const _
    dda := (db.const_mul _).neg
    ddb := db
  }

lemma lapse_one : (P.clock T).lapse (fun _ => P.lapse) = fun _ => 1 := by
  funext p
  change (rise P.m T _)⁻¹ * (rise P.m T _ / P.lapse) * _ = _
  rw [mul_assoc, div_mul_cancel₀ _ h.lapse.ne', inv_mul_cancel₀ (rise_pos ..).ne']

lemma exists_time {t : ℝ} (ht : 0 < P.V t) : ∃ v, (P.clock T).T v = t := by
  refine ⟨T + Real.log (P.V t) * (4 * P.m), ?_⟩
  have hm4 := (mul_pos (show 0 < (4 : ℝ) by norm_num) h.m).ne'
  unfold clock rise
  dsimp only
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hm4, Real.exp_log ht,
    V, add_sub_cancel_left, mul_div_cancel_left₀ _ h.d.ne']

end Ok

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E} {n : ℕ∞ω}

lemma rise_cd {m : E → ℝ} {f : E → ℝ}
    (hm : ContDiffAt ℝ n m z) (hf : ContDiffAt ℝ n f z) (h : 0 < m z) :
    ContDiffAt ℝ n (fun y => rise (m y) T (f y)) z :=
  ((hf.sub contDiffAt_const).div (contDiffAt_const.mul hm)
    (mul_pos (by norm_num) h).ne').exp

lemma time_cd {A : E → Patch} {f : E → ℝ}
    (hA : ContDiffAt ℝ n A z) (hf : ContDiffAt ℝ n f z) (h : (A z).Ok) :
    ContDiffAt ℝ n (fun y => ((A y).clock T).T (f y)) z :=
  ((rise_cd T hA.fst hf h.m).sub hA.snd).div (contDiffAt_const.sub hA.snd) h.d.ne'

variable {A : E → Patch} {p : E → Pt}
variable (hA : ContDiffAt ℝ n A z) (hp : ContDiffAt ℝ n p z)
variable (h : (A z).Ok) (hw : 0 < (p z).w)
include hA hp h hw

lemma old_cd : ContDiffAt ℝ n (fun y => ((A y).clock T).old (p y)) z := by
  have hr := rise_cd T hA.fst hp.pt_v h.m
  exact ((hp.pt_w.inv hw.ne').sub ((contDiffAt_const.mul hA.fst).sub
    (contDiffAt_const.mul hr))).div hr (rise_pos ..).ne'

lemma slot_cd : ContDiffAt ℝ n (fun y => ((A y).clock T).slot (p y)) z := by
  have m4 := (contDiffAt_const (c := (4 : ℝ))).mul hA.fst
  have hr := rise_cd T hA.fst hp.pt_v h.m
  have hL := m4.mul ((contDiffAt_const (c := (1 : ℝ))).sub hA.snd)
  have hd := hr.div m4 (mul_pos (by norm_num) h.m).ne'
  exact (((old_cd T hA hp h hw).prodMk (hp.pt_w.inv hw.ne')).prodMk
      (hr.div hL h.lapse.ne')).prodMk
    ((((contDiffAt_const.mul hA.fst).sub (contDiffAt_const.mul hr)).prodMk
      (contDiffAt_const.mul hd).neg).prodMk (hr.prodMk hd))

lemma map_cd (hx : 0 < ((A z).clock T).old (p z)) :
    ContDiffAt ℝ n (fun y => ((A y).clock T).map (p y)) z :=
  ((time_cd T hA hp.pt_v h).prodMk
    ((old_cd T hA hp h hw).inv hx.ne')).prodMk hp.pt_u

end

lemma Ok.regular_neighborhood {P T} (h : Ok P) {p : Pt}
    (hr : (P.clock T).Regular p) :
    ∀ᶠ q in 𝓝 p, (P.clock T).Regular q := by
  have hx : ContinuousAt (P.clock T).old p :=
    (old_cd (n := 1) T contDiffAt_const contDiffAt_id h hr.w).continuousAt
  have hw : ContinuousAt Pt.w p := continuous_fst.snd.continuousAt
  filter_upwards [hw.eventually (lt_mem_nhds hr.w), hx.eventually (lt_mem_nhds hr.old)]
    with q hw hx
  exact h.regular _ hw hx

end Patch
end

/-! ## Adapted Schwarzschild model

In adapted gauge the AP variables for Schwarzschild extend smoothly
even to V=0. Where V>0 we check that converting this model to
ordinary AP coordinates gives back Schwarzschild. Hence the
curvature equations there follow by gauge covariance; the rest
of the system follows by differential identities. -/

private lemma full_of_right {p : Pt} {e : ℝ} {l : Pt → ℝ} {s : Pt → State}
    (hs : ContDiffAt ℝ 1 s p) (hl : ContDiffAt ℝ 1 l p)
    (hg : (s p).Good p.w (l p))
    (h : ∀ᶠ q in 𝓝 p, p.v < q.v → FullAt e l s q) :
    FullAt e l s p := by
  apply FullAt.of_frequently hs hl hg
  intro hno
  have ht : Tendsto (fun t => ((t, p.w), p.u)) (𝓝[>] p.v) (𝓝 p) :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds).mono_left
      nhdsWithin_le_nhds
  obtain ⟨_, hyes, hno, hlt⟩ :=
    ((ht.eventually h).and ((ht.eventually hno).and self_mem_nhdsWithin)).exists
  exact hno (hyes hlt)

/-- To recover all equations through an initial face, it suffices to know the
curvature equations just to its future. Uses the subsidiary system inside
and closure for the one-sided limit. -/
public lemma full_of_F_right {p : Pt} {e : ℝ} {l : Pt → ℝ} {s : Pt → State}
    (he : IsEquiv s) (hi : IsInv l)
    (h : ∀ᶠ q in 𝓝 p, p.v ≤ q.v → q.u ≠ 0 ∧ q.w ≠ 0 ∧ ContDiffAt ℝ 2 s q ∧ ContDiffAt ℝ 2 l q ∧
      (s q).Good q.w (l q) ∧ (p.v < q.v → F e l s q = 0)) :
    FullAt e l s p := by
  obtain ⟨_, _, hs, hl, hg, _⟩ := h.self_of_nhds le_rfl
  have h12 : (1 : ℕ∞ω) ≤ 2 := by decide
  apply full_of_right (hs.of_le h12) (hl.of_le h12) hg
  filter_upwards [h, h.eventually_nhds] with q hq hn hlt
  obtain ⟨hu, hw, hqs, hql, hqg, _⟩ := hq hlt.le
  apply Syz.fullAt_of_F_zero hw (he q hu) (hi q hu) hqs hql hqg
  filter_upwards [hn, Pt.vL.continuous.continuousAt.eventually (lt_mem_nhds hlt)]
    with z hz hv
  exact (hz (le_of_lt hv)).2.2.2.2.2 hv

namespace Patch

@[expose] public section

/-- An algebraic presentation of the model, treating r and x
as independent arguments here. -/
def raw (m d V x r : ℝ) : State :=
  let U := 3 - x
  let A := U * (2 * m + r) * r⁻¹ ^ 2 * d
  .mk (y (A / 2))
    (quad 0 (-V) 0 0)
    (quad 0 0 ((-U * r⁻¹ / 2 : ℝ) : ℂ) 0)
    (quad 0 ((2 * m - 3 * V : ℝ) : ℂ) 0 0)
    (y (-x * A - U ^ 2 * r⁻¹ * d))
    (fun j => if j = 2 then (((x * r⁻¹) ^ 3 * m : ℝ) : ℂ) else 0)

def model (P : Patch) (p : Pt) : State :=
  raw P.m P.d (P.V p.v) p.w⁻¹ (P.radius p.v p.w⁻¹)

end

private lemma raw_change (m d V x r : ℝ) (hm : m ≠ 0) (hd : d ≠ 0)
    (hv : V ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0)
    (eq : r = 2 * m - V * (3 - x)) :
    Slot.act (Slot.mk x r (V / (4 * m * d)) (2 * m - 3 * V) (-(3 * (V / (4 * m)))) V (V / (4 * m)))
        (raw m d V x r) =
      Sch.rest m r⁻¹ := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  apply State.ext
  · apring [mul_inv_cancel₀ hm, mul_inv_cancel₀ hd, mul_inv_cancel₀ hv,
      mul_inv_cancel₀ hr, eq]
  · apring [mul_inv_cancel₀ hv, mul_inv_cancel₀ hx, mul_inv_cancel₀ hr]

section
variable (m d V x r w l : ℝ)

attribute [local irreducible] rot

private lemma raw_turn (z : ℂ) :
    raw m d V x r = (raw m d V x r).turn z := by apring

private lemma raw_det (hw : w * x = 1) :
    (raw m d V x (2 * m - V * (3 - x))).det w = ((2 * m - V * (3 - x)) * w) ^ 2 := by
  apring [hw]

attribute [local irreducible] State.Z

private lemma raw_Z : (raw m d V x r).Z w 3 = 0 := by
  rw [State.Z_3]; apring

private lemma raw_Y (hw : w * x = 1) (hl : l ≠ 0) :
    l • (raw m d V x r).Y w l =
      quad 1 0 0 (((3 - x) ^ 2 * d * w ^ 2 * r⁻¹ : ℝ) : ℂ) := by
  rw [State.Y_row, ← Complex.coe_smul, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hl), one_smul]
  apring [hw]

end

public section

variable (P : Patch) (p : Pt)

lemma model_equiv : IsEquiv P.model :=
  fun _ _ _ _ => raw_turn ..

lemma model_ψ : (P.model p).ψ 4 = 0 := rfl

/-- Transforming the model recovers the stationary state. -/
lemma Ok.model_act {P T} (h : Ok P) {p} (hr : (P.clock T).Regular p) :
    (P.clock T).act P.model p = Sch.rest P.m p.w := by
  unfold Clock.act model
  rw [show ((P.clock T).map p).w⁻¹ = _ from inv_inv _,
    show ((P.clock T).map p).v = (P.clock T).T p.v from rfl,
    h.radius_old, h.V_clock]
  have eq := (h.radius_old T p).symm
  rw [radius, h.V_clock] at eq
  exact (raw_change _ _ _ _ _ h.m.ne' h.d.ne' (rise_pos ..).ne' hr.old.ne'
    (inv_ne_zero hr.w.ne') eq).trans (congrArg _ (inv_inv _))

lemma model_Z : (P.model p).Z p.w 3 = 0 := raw_Z ..

namespace Ok
variable {P p} (h : P.Ok) (hw : 0 < p.w)
include h hw

lemma model_good (hr : 0 < P.radius p.v p.w⁻¹) :
    (P.model p).Good p.w P.lapse := by
  refine ⟨h.lapse, ?_⟩
  rw [model, radius, raw_det _ _ _ _ _ (mul_inv_cancel₀ hw.ne')]
  exact pow_pos (mul_pos hr hw) 2

lemma model_Y :
    P.lapse • (P.model p).Y p.w P.lapse =
      quad 1 0 0 (((3 - p.w⁻¹) ^ 2 * P.d * p.w ^ 2 * (P.radius p.v p.w⁻¹)⁻¹ : ℝ) : ℂ) :=
  raw_Y _ _ _ _ _ _ _ (mul_inv_cancel₀ hw.ne') h.lapse.ne'

lemma model_speed :
    (P.model p).speed p.w P.lapse =
      (3 - p.w⁻¹) ^ 2 * P.d * p.w ^ 2 * (P.radius p.v p.w⁻¹)⁻¹ := by
  rw [State.speed, model_Z, map_zero, sub_zero]
  have he := congrArg Complex.re (congrFun (h.model_Y hw) 3)
  rw [quad_3, Complex.ofReal_re, Pi.smul_apply] at he
  simpa using he

lemma model_out (hr : 0 < P.radius p.v p.w⁻¹) (hx : p.w⁻¹ ≠ 3) :
    0 < (P.model p).speed p.w P.lapse := by
  rw [h.model_speed hw]
  exact mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hx))) h.d)
    (pow_pos hw 2)) (inv_pos.mpr hr)

end Ok

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E} {k : ℕ∞ω}
variable {A : E → Patch} {t x : E → ℝ}

lemma V_cd (ha : ContDiffAt ℝ k A z) (ht : ContDiffAt ℝ k t z) :
    ContDiffAt ℝ k (fun y => (A y).V (t y)) z :=
  ha.snd.add ((contDiffAt_const.sub ha.snd).mul ht)

lemma radius_cd (ha : ContDiffAt ℝ k A z) (ht : ContDiffAt ℝ k t z)
    (hx : ContDiffAt ℝ k x z) :
    ContDiffAt ℝ k (fun y => (A y).radius (t y) (x y)) z :=
  (contDiffAt_const.mul ha.fst).sub ((V_cd ha ht).mul (contDiffAt_const.sub hx))

lemma model_cd {p : E → Pt} (ha : ContDiffAt ℝ k A z) (hp : ContDiffAt ℝ k p z)
    (hw : 0 < (p z).w) (hr : 0 < (A z).radius (p z).v (p z).w⁻¹) :
    ContDiffAt ℝ k (fun y => (A y).model (p y)) z := by
  have hm : ContDiffAt ℝ k (fun y => (A y).m) z := ha.fst
  have hd : ContDiffAt ℝ k (fun y => (A y).d) z := contDiffAt_const.sub ha.snd
  have hw' : ContDiffAt ℝ k (fun y => (p y).w⁻¹) z := hp.pt_w.inv hw.ne'
  have hv := V_cd ha hp.pt_v
  have hr' := radius_cd ha hp.pt_v hw'
  unfold model raw
  ap_reg
  exact hr.ne'

end

lemma model_cd_spacetime {k : ℕ∞ω} (hw : 0 < p.w) (hr : 0 < P.radius p.v p.w⁻¹) :
    ContDiffAt ℝ k P.model p :=
  model_cd contDiffAt_const contDiffAt_id hw hr

end
namespace Ok
variable {P : Patch} {p : Pt} (h : P.Ok)
include h

private lemma model_F (hw : 0 < p.w) (hr : 0 < P.radius p.v p.w⁻¹)
    (hu : p.u ≠ 0) (hv : 0 < P.V p.v) :
    F 1 (fun _ => P.lapse) P.model p = 0 := by
  obtain ⟨v, ht⟩ := h.exists_time 0 hv
  let q : Pt := ((v, (P.radius p.v p.w⁻¹)⁻¹), p.u)
  have hx : (P.clock 0).old q = p.w⁻¹ := by
    apply (h.radius_mono 0 v).injective
    trans q.w⁻¹
    · exact h.radius_old 0 q
    · rw [ht]; exact inv_inv _
  have reg : (P.clock 0).Regular q :=
    h.regular 0 (inv_pos.mpr hr) (hx.symm ▸ inv_pos.mpr hw)
  have map : (P.clock 0).map q = p := by
    rw [Clock.map, hx, inv_inv]
    exact Prod.ext (Prod.ext ht rfl) rfl
  have ds : DifferentiableAt ℝ P.model ((P.clock 0).map q) := by
    rw [map]
    exact (P.model_cd_spacetime p (k := 1) hw hr).differentiableAt (by simp)
  rw [← map]
  apply (reg.F_zero_iff _ ds (differentiableAt_const _)).mp
  have act : (P.clock 0).act P.model =ᶠ[𝓝 q] (fun z => Sch.rest P.m z.w) :=
    (h.regular_neighborhood reg).mono fun _ hz => h.model_act hz
  rw [h.lapse_one, F_congr act .rfl]
  exact (Sch.fullAt_rest _ (p := q) hu).F_eq_zero

public lemma model_full (hw : 0 < p.w)
    (hr : 0 < P.radius p.v p.w⁻¹) (hu : p.u ≠ 0) (hv : 0 ≤ P.V p.v) :
    FullAt 1 (fun _ => P.lapse) P.model p := by
  apply full_of_F_right (P.model_equiv) (fun _ _ _ _ => rfl)
  have w' : ContDiffAt ℝ 1 Pt.w p := contDiffAt_id.fst.snd
  have r' : ContDiffAt ℝ 1 (fun z : Pt => P.radius z.v z.w⁻¹) p :=
    radius_cd contDiffAt_const contDiffAt_id.fst.fst (w'.inv hw.ne')
  filter_upwards [continuous_snd.continuousAt.eventually_ne hu,
    w'.continuousAt.eventually (lt_mem_nhds hw),
    r'.continuousAt.eventually (lt_mem_nhds hr)] with q hqu hqw hqr _
  refine ⟨hqu, ne_of_gt hqw, P.model_cd_spacetime _ hqw hqr, contDiffAt_const,
    h.model_good hqw hqr, fun hlt => h.model_F hqw hqr hqu (hv.trans_lt ?_)⟩
  exact add_lt_add_right (mul_lt_mul_of_pos_left hlt h.d) _

end Ok
end Patch

end Redshift

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
