module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Scale
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom.Motion
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.CAt.AutoCAt
import OAI.MathematicalPhysics.NewtonianGravity.Convergence

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
open Real Filter Transmission Triple
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.Pair FastNormed FastBox
set_option maxSynthPendingDepth 3
open Euler hiding State
open Hom
attribute [local instance] boxCenter

namespace Crossing

structure Model where
  s : Side
  s' : Side
  R : ℝ
  /-- Energy in crossing units. Arguments (spin multiplier u, small parameter t). -/
  h : Pair → ℝ
  j : Pair → ℝ
  lat : Pair → ℝ
  /-- Limiting arc (t=0) goes from clock -a to a, with fee δ. -/
  P : ℝ → Track
  a : ℝ → ℝ
  δ : ℝ → Pair
  /-- Small parameter. -/
  scale : ℕ → ℝ
  /-- Unit. -/
  k : ℕ → ℝ

namespace Model
variable (d : Model) (m : Wedge) (L : Leg)

structure Arc (u : ℝ) : Prop where
  h : CAt ∞ d.h (u, 0)
  j : CAt ∞ d.j (u, 0)
  lat : CAt ∞ d.lat (u, 0)
  complete : (d.P u).Complete m.frame.b (d.h (u, 0)) (d.j (u, 0))
  pos : 0 < d.a u
  span : (d.P u).Span m.frame.b (d.h (u, 0)) (d.j (u, 0))
    (-d.a u) (d.a u) d.s d.s' d.R d.R (d.δ u)

def site (s : Side) (n : ℕ) (u : ℝ) (x : State) : RPt 3 :=
  Space.red m s (d.k n * d.R) energy
    (d.k n * d.j (u, d.scale n), d.scale n • toCut m d.R x)

structure Valid (B C : Gate) : Prop where
  R : 0 < d.R
  δ : ContinuousAt d.δ 1
  arc : ∀ᶠ u in 𝓝 1, d.Arc m u
  scale : Tendsto d.scale atTop (𝓝 0)
  k n : 0 < d.k n
  h u n : d.h (u, d.scale n) = energy * (d.k n)^2
  j n {u} : 0 < u → d.j (u, d.scale n) ≠ 0
  lat n {u} : 0 < u → d.R * d.scale n = d.j (u, d.scale n) * d.lat (u, d.scale n)
  source n u x : B.point n u 0 x = d.site m d.s n u x
  target n u x : C.point n u 0 x = d.site m d.s' n u x

def start (u : ℝ) : ℝ × FullPort :=
  (d.h (u, 0), FullPort.plane (d.j (u, 0), 0))

def Safe (y : ℝ × FullPort) : Prop :=
  L.At m d.s d.R d.s' d.R y.1 y.2 ∧ 0 < L.time y.1 y.2

structure Base (u : ℝ) : Prop where
  arc : d.Arc m u
  safe : ∀ᶠ y in 𝓝 (d.start u), d.Safe m L y
  planar : L.Planar (d.h (u, 0)) (d.j (u, 0)) 0 0 (d.δ u)

variable {d m L} {u : ℝ} {B C : Gate}

lemma Valid.base (h : d.Valid m B C) (g : Setup m) :
    ∃ L, ∀ᶠ u in 𝓝 1, d.Base m L u := by
  have a := h.arc.self_of_nhds
  obtain ⟨L, l⟩ := g.leg g.pos (a.span.radial_source.on g.frame)
    (a.span.radial_target.on g.frame) (a.span.hop g.frame)
  refine ⟨L, ?_⟩
  have ht : 0 < (d.δ 1).1 := by
    rw [← a.span.fee]
    exact a.complete.duration (neg_lt_self a.pos)
  have hs : ∀ᶠ y in 𝓝 (d.start 1), d.Safe m L y := l.every (d := .future) ht
  have i : ContinuousAt (fun u => ((u, 0):Pair)) 1 := continuousAt_id.prodMk continuousAt_const
  have ch : ContinuousAt (fun u => d.h (u, 0)) 1 :=
    a.h.continuousAt.comp (f := fun u => (u, 0)) i
  have cj : ContinuousAt (fun u => d.j (u, 0)) 1 :=
    a.j.continuousAt.comp (f := fun u => (u, 0)) i
  have cs : ContinuousAt d.start 1 :=
    ch.prodMk (((continuousAt_const.prodMk cj).prodMk continuousAt_const).prodMk
      continuousAt_const)
  have cp : ContinuousAt (fun u => (d.h (u, 0), d.j (u, 0), (0 : W), (0 : W), d.δ u)) 1 :=
    ch.prodMk (cj.prodMk (continuousAt_const.prodMk (continuousAt_const.prodMk h.δ)))
  filter_upwards [h.arc, cs.eventually hs.eventually_nhds, cp.eventually l.nearby] with u a s p
  exact ⟨a, s, p (a.span.hop g.frame)⟩

/-! ### Smooth division and transport -/

variable (d m L)

abbrev Input := (ℝ × State) × ℝ

def pulse (y : Input) : Pulse :=
  (d.j (y.1.1, y.2), 0, toCut m d.R y.1.2, d.lat (y.1.1, y.2), y.2)

def push (y : Input) : ℝ × FullPort :=
  (d.h (y.1.1, y.2), send (d.pulse m y))

def micro (y : Input) : Port 3 :=
  (L.out (d.push m y).1 (d.push m y).2).2

def next (y : Input) : State :=
  fromCut m d.R (rise (d.micro m L) y)

lemma tilt_at_zero (u x) : tilt (d.pulse m ((u, x), 0)) = 0 :=
  tilt_zero ..

lemma push_zero (u x) : d.push m ((u, x), 0) = d.start u :=
  Prod.ext rfl (send_center ..)

lemma push_port (u x t) : (d.push m ((u, x), t)).2.2 = t • toCut m d.R x :=
  zero_add _

variable {d m L}

namespace Base
variable (h : d.Base m L u) (x : State)
include h

lemma micro_zero : d.micro m L ((u, x), 0) = 0 := by
  rw [micro, push_zero]
  exact h.planar.port_zero

lemma cat_pulse : CAt ∞ (d.pulse m) ((u, x), 0) := by
  unfold pulse
  cd [h.arc.j, h.arc.lat]

lemma cat_push : CAt ∞ (d.push m) ((u, x), 0) := by
  have hs : CAt ∞ send (d.pulse m ((u, x), 0)) := cat_send ..
  unfold push; cd [h.arc.h, hs, h.cat_pulse x]

lemma safe_push : ∀ᶠ y in 𝓝 (d.push m ((u, x), 0)), d.Safe m L y := by
  rw [push_zero]; exact h.safe

lemma cat_micro : CAt ∞ (d.micro m L) ((u, x), 0) := by
  have e := (AnalyticAt.cAt (h.safe_push x).self_of_nhds.1.analytic).comp ((u, x), 0) (h.cat_push x)
  exact e.snd

lemma cat_next : CAt ∞ (d.next m L) ((u, x), 0) := by
  unfold next
  cd [cat_rise (h.cat_micro x)]

lemma transfer (g : Setup m) (hp : 0 < d.R) :
    Transfer m.nu (d.P u).V (d.P u).S (-d.a u) (d.a u) x (d.next m L ((u, x), 0)) := by
  have hi := rise_deriv ((h.cat_push x).contDiffAt.differentiableAt (by simp))
  have ho := rise_deriv ((h.cat_micro x).contDiffAt.differentiableAt (by simp))
  have e : (rise (d.push m) ((u, x), 0)).2.2 = toCut m d.R x := by
    have h₁ : HasDerivAt (fun t => (d.push m ((u, x), t)).2.2)
        (rise (d.push m) ((u, x), 0)).2.2 0 := hi.snd.snd
    simp only [push_port] at h₁
    have h₂ := (hasDerivAt_id' (0 : ℝ)).smul_const (toCut m d.R x)
    rw [one_smul] at h₂
    exact h₁.unique h₂
  have hy := hi.continuousAt.eventually (h.safe_push x)
  have tr := Leg.transfer (f := fun t => d.push m ((u, x), t))
    g.space g.frame h.arc.complete h.arc.span h.planar
    (push_zero ..) (hy.mono fun _ h => h.1) hi ho
  rw [e, ← fromCut_apply, g.from_to hp] at tr
  exact tr

lemma next_mul (g : Setup m) (hp : 0 < d.R) (t) :
    d.micro m L ((u, x), t) = t • toCut m d.R (d.next m L ((u, x), t)) := by
  rw [next, g.to_from hp, rise_mul, h.micro_zero, sub_zero]

end Base

/-! ### Physical connector -/

variable (d m L)

structure Regular (y : Input) : Prop where
  u_pos : 0 < y.1.1
  base : d.Base m L y.1.1
  tilt_lt : |tilt (d.pulse m y)| < 1
  cont : ContinuousAt (d.push m) y
  safe : d.Safe m L (d.push m y)

def fee (n : ℕ) (p : ℝ × State) : Pair :=
  L.fee (d.k n) (d.push m (p, d.scale n)).1 (d.push m (p, d.scale n)).2

variable {d m L}

lemma regular (h : ∀ᶠ u in 𝓝 1, d.Base m L u) (x) :
    ∀ᶠ y in 𝓝 ((1, x), 0), d.Regular m L y := by
  have b := h.self_of_nhds
  have cp := b.cat_push x
  have ct := (ContDiff.cAt cd_tilt).comp ((1, x), 0) (b.cat_pulse x)
  have i : Tendsto (fun y : Input => y.1.1) (𝓝 ((1, x), 0)) (𝓝 1) :=
    continuousAt_fst.fst
  have e : |tilt (d.pulse m ((1, x), 0))| < 1 := by rw [tilt_at_zero, abs_zero]; exact zero_lt_one
  filter_upwards [i.eventually (lt_mem_nhds zero_lt_one), i.eventually h,
    ct.continuousAt.abs.eventually (gt_mem_nhds e),
    cp.eventually, cp.continuousAt.eventually (b.safe_push x)] with _ a b c p s
  exact ⟨a, b, c, p.continuousAt, s⟩

lemma Valid.stride (v : d.Valid m B C) (g : Setup m)
    {n : ℕ} {x} (h : d.Regular m L ((u, x), d.scale n)) :
    Stride m energy .future (u, x) (B.point n u 0 x)
      (C.point n u 0 (d.next m L ((u, x), d.scale n))) (d.fee m L n) := by
  have hu : 0 < u := h.u_pos
  have hp := h.safe.1
  constructor
  · obtain ⟨hr, hs⟩ := send_red (a := 0) (w := toCut m d.R x)
      (v.j n hu) (v.lat n hu) h.tilt_lt
    have hh := hp.hop (v.k n) (v.h u n) hr hs
    rw [Prod.mk_zero_zero, zero_add] at hh
    have ho := h.base.next_mul x g v.R (d.scale n)
    change d.micro m L ((u, x), d.scale n) = _ at ho
    rw [v.source, v.target, site, site, ← ho]
    exact hh
  · exact Leg.fee_sign (d := .future) h.safe.2 (v.k n)
  · have hc : ContinuousAt (fun p => d.push m (p, d.scale n)) (u, x) :=
      h.cont.comp (f := fun p => (p, d.scale n)) (continuousAt_id.prodMk continuousAt_const)
    have hd := (hp.fee_cont (d.k n)).comp (f := fun p => d.push m (p, d.scale n)) hc
    exact hd

lemma Valid.connector (v : d.Valid m B C) (g : Setup m) :
    ∃ T, Connector m energy B C T ∧
      ∀ᶠ u in 𝓝 1, ∀ x,
        Transfer m.nu (d.P u).V (d.P u).S (-d.a u) (d.a u) x (T (u, x)) := by
  obtain ⟨L, h⟩ := v.base g
  refine ⟨fun p => d.next m L (p, 0), ?_, h.mono fun _ b x => b.transfer x g v.R⟩
  intro x
  refine ⟨fun n p => d.next m L (p, d.scale n), ?_, Travels.of_stride (d.fee m L) ?_⟩
  · exact (cConv_id.prodMk (cConv_const v.scale)).post
      (cConv_fixed (h.self_of_nhds.cat_next x))
  have t : Tendsto (fun q => (q.2, d.scale q.1)) (atTop ×ˢ 𝓝 ((1 : ℝ), x)) (𝓝 ((1, x), 0)) :=
    tendsto_snd.prodMk_nhds (v.scale.comp tendsto_fst)
  filter_upwards [t.eventually (regular h x)] with ⟨n, u, x⟩ h
  exact v.stride g h

end Model

/-! ### The two models -/

variable (m : Wedge) (σ : ℕ → ℝ) (R : ℝ)

/-- Inner arc at cut radius R, unit σ and parameter √σ. -/
def inner : Model where
  s := .past
  s' := .future
  R := R
  h p := energy * (p.2^2)^2
  j p := p.1
  lat p := R * p.2 / p.1
  P := Track.turn m.frame.b
  a u := turnTime m.frame.b u R
  δ u := turnFee m.frame.b u R R
  scale n := √(σ n)
  k := σ

/-- Outer arc at cut radius R, parameter σ. -/
def exterior : Model where
  s := .future
  s' := .past
  R := R
  h _ := energy
  j p := p.2 * p.1
  lat p := R / p.1
  P _ := Track.collapse m.frame.b
  a _ := arcosh (m.frame.b/R)
  δ _ :=
    let a := arcosh (m.frame.b/R)
    (Track.collapse m.frame.b).fee m.frame.b (-a) a
  scale := σ
  k _ := 1

lemma inner_site (hs : ∀ n, 0 < σ n) (s n u x) :
    bare m s (σ n * R) (σ n) u x = (inner m σ R).site m s n u x := by
  rw [bare, toCut_mul m (hs n), smul_smul,
    show σ n * (√(σ n))⁻¹ = √(σ n) by est [hs n]]
  rfl

lemma exterior_site (s n u x) :
    bare m s R (σ n) u x = (exterior m σ R).site m s n u x := by
  simp only [Model.site, exterior, bare, one_mul]

end Crossing

open Crossing

namespace Setup
variable {m : Wedge} {σ : ℕ → ℝ} {R : ℝ} {B C : Gate}

/-- Inner crossing (past gate to future gate). -/
public theorem turn_connector (g : Setup m)
    (hs : ∀ n, 0 < σ n) (ht : Tendsto σ atTop (𝓝 0))
    (hR : 1 / m.frame.b < R)
    (hB : ∀ n u x, B.point n u 0 x = bare m .past (σ n * R) (σ n) u x)
    (hC : ∀ n u x, C.point n u 0 x = bare m .future (σ n * R) (σ n) u x) :
    ∃ T, Connector m energy B C T ∧
      ∀ᶠ u in 𝓝 1, ∀ x,
        Transfer m.nu tanh (fun t => (cosh t)⁻¹)
          (-turnTime m.frame.b u R) (turnTime m.frame.b u R) x (T (u, x)) := by
  refine Model.Valid.connector (d := inner m σ R) ?_ g
  constructor
  · exact (one_div_pos.mpr g.b_pos).trans hR
  · exact turnFee_tendsto g.b_pos zero_lt_one hR hR
      tendsto_id tendsto_const_nhds tendsto_const_nhds
  · have h : ContinuousAt (fun u => u / m.frame.b) 1 := continuousAt_id.div_const _
    filter_upwards [lt_mem_nhds zero_lt_one, h.eventually (gt_mem_nhds hR)] with u hu hr
    constructor <;> dsimp only [Crossing.inner]
    · cd
    · cd
    · cd; exact hu.ne'
    · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]; exact Track.turn_complete g.b_pos hu
    · exact turnTime_pos g.b_pos hu hr
    · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]; exact Track.turn_span g.b_pos hu hr hr
  · simpa only [Crossing.inner, sqrt_zero] using ht.sqrt
  · exact hs
  · intro u n; simp only [Crossing.inner, sq_sqrt (hs n).le]
  · exact fun _ _ h => h.ne'
  · exact fun _ _ h => (mul_div_cancel₀ _ h.ne').symm
  · exact fun n u x => (hB ..).trans (inner_site m σ R hs ..)
  · exact fun n u x => (hC ..).trans (inner_site m σ R hs ..)

/-- Outer recollapse crossing (future gate to past gate). -/
public theorem collapse_connector (g : Setup m)
    (hs : ∀ n, 0 < σ n) (ht : Tendsto σ atTop (𝓝 0))
    (hR : 0 < R) (hlt : R < m.frame.b)
    (hB : ∀ n u x, B.point n u 0 x = bare m .future R (σ n) u x)
    (hC : ∀ n u x, C.point n u 0 x = bare m .past R (σ n) u x) :
    ∃ T, Connector m energy B C T ∧
      ∀ᶠ u in 𝓝 1, ∀ x,
        Transfer m.nu (fun t => -tanh t) (fun _ => 0)
          (-arcosh (m.frame.b/R)) (arcosh (m.frame.b/R)) x (T (u, x)) := by
  refine Model.Valid.connector (d := exterior m σ R) ?_ g
  constructor
  · exact hR
  · exact continuousAt_const
  · have e : 2 * energy * m.frame.b^2 = -m.frame.b^2 := by unfold energy; ring
    filter_upwards [lt_mem_nhds zero_lt_one] with u hu
    constructor <;> dsimp only [exterior]
    · cd
    · cd
    · cd; exact hu.ne'
    · rw [zero_mul]; exact Track.collapse_complete g.b_pos g.b_pos e
    · exact arcosh_pos ((one_lt_div hR).mpr hlt)
    · rw [zero_mul]; exact Track.collapse_span g.b_pos e hR hlt
  · exact ht
  · exact fun _ => zero_lt_one
  · intro u n; simp only [exterior, one_pow, mul_one]
  · exact fun n _ h => (mul_pos (hs n) h).ne'
  · intro n u hu
    change R * σ n = σ n * u * (R/u)
    rw [mul_assoc, mul_div_cancel₀ _ hu.ne', mul_comm]
  · exact fun n u x => (hB ..).trans (exterior_site m σ R ..)
  · exact fun n u x => (hC ..).trans (exterior_site m σ R ..)

end Setup

/-! ### Making the seams

It remains to identify the linear relation if the limiting laws are known to
sample the two tails of the same linear ODE. We give this argument here, deferring
the actual sampling calculation.
-/

@[expose] public section

/-- Phase choices and frames, in the notation of `LinearSpec`. -/
structure Tune where
  d : ℝ
  θ : ℝ → Pair
  A : Side → ℝ → Frames

structure Tuned (m : Wedge) (τ : Tune) : Prop where
  smooth (s) : CAt ∞ (τ.A s) 1
  good : ∀ᶠ u in 𝓝 1, GoodAt m.nu τ.d u (τ.θ u) (fun s => τ.A s u)

/-- Sampling condition on a limiting law. Here `t` is the (signed) clock
of the cut, `v,r` are the variational coefficients; remaining parameters
as in `Transmission.Sample`. -/
structure Samples (m : Wedge) (law : Bend × ℝ → State) (v r : ℝ → ℝ)
    (t : ℝ) (s dir : Side) (Ψ L : ℝ) (A : Frames) : Prop where
  linear : IsLinearMap ℝ law
  datum {x l} : law (x, l) = 0 → l = 0
  sample {z x l} : Solves m.nu v r z → z t = law (x, l) →
    Sample m.nu z s dir Ψ L (read A x)

abbrev SamplesTurn (m : Wedge) (τ : Tune) (s : Side) (R L u : ℝ)
    (law : Bend × ℝ → State) :=
  Samples m law tanh (fun t => (cosh t)⁻¹) (s.time (turnTime m.frame.b u R))
    s s (τ.d - log u - L) L (τ.A s u)

abbrev SamplesCollapse (m : Wedge) (τ : Tune) (s : Side) (R L u : ℝ)
    (law : Bend × ℝ → State) :=
  Samples m law (fun t => -tanh t) (fun _ => 0) (s.flip.time (arcosh (m.frame.b/R)))
    s s.flip L L (τ.A s u)

variable {m : Wedge}

private theorem clean {v r : ℝ → ℝ} {t t'} {s s' e e'} {Ψ L} {A A'}
    {f f' : Bend × ℝ → State} {T : State → State} {p : Pair}
    (hv : Continuous v) (hr : Continuous r)
    (h : Samples m f v r t s e Ψ L A)
    (h' : Samples m f' v r t' s' e' Ψ L A')
    (tr : ∀ x, Transfer m.nu v r t t' x (T x))
    (test : ∀ z x y, Solves m.nu v r z →
       Sample m.nu z s e Ψ L (read A x) → Sample m.nu z s' e' Ψ L (read A' y) →
       y = rotate p x ∧ (x = 0 → z = 0)) :
    Clean f f' T p := by
  refine ⟨h.linear, h'.linear, linear_of_transfer hv hr tr, ?_⟩
  intro x y l r hxy
  obtain ⟨z, hz, a, b⟩ := tr (f (x, l))
  rw [hxy] at b
  obtain ⟨e, q⟩ := test z x y hz (h.sample hz a) (h'.sample hz b)
  refine ⟨e, fun hx => ?_⟩
  rw [q hx] at a b
  exact ⟨h.datum a.symm, h'.datum b.symm⟩

theorem continuous_tanh : Continuous tanh := by
  rw [funext tanh_eq_sinh_div_cosh]
  exact continuous_sinh.div continuous_cosh (fun _ => (cosh_pos _).ne')

theorem continuous_sech : Continuous (fun t => (cosh t)⁻¹) :=
  continuous_cosh.inv₀ (fun _ => (cosh_pos _).ne')

namespace Setup

variable {τ : Tune} {R L : ℝ} {σ : ℕ → ℝ}

private def pair (past future : Bend) : Side → Bend
  | .past => past
  | .future => future

theorem turn_seam (g : Setup m) (t : Tuned m τ) {I : Side → Gate}
    (hs : ∀ n, 0 < σ n) (ht : Tendsto σ atTop (𝓝 0))
    (hR : 1 / m.frame.b < R)
    (hp : ∀ s n u x, (I s).point n u 0 x = bare m s (σ n * R) (σ n) u x)
    (h : ∀ s, ∀ᶠ u in 𝓝 1, SamplesTurn m τ s R L u ((I s).law u 0)) :
    Seam m energy (I .past) (I .future) (fun _ => 0) := by
  obtain ⟨T, c, e⟩ := g.turn_connector hs ht hR (hp _) (hp _)
  refine ⟨T, c, ?_⟩
  filter_upwards [h .past, h .future, e, t.good] with u a b tr hu
  refine clean continuous_tanh continuous_sech a b tr ?_
  intro z x y hz hx hy
  rw [rotate_nil]
  exact hu.turn L hz (pair x y) (by intro s; cases s; exact hy; exact hx)

theorem collapse_seam (g : Setup m) (t : Tuned m τ) {O : Side → Gate}
    (hs : ∀ n, 0 < σ n) (ht : Tendsto σ atTop (𝓝 0))
    (hR : 0 < R) (hlt : R < m.frame.b)
    (hp : ∀ s n u x, (O s).point n u 0 x = bare m s R (σ n) u x)
    (h : ∀ s, ∀ᶠ u in 𝓝 1, SamplesCollapse m τ s R L u ((O s).law u 0)) :
    Seam m energy (O .future) (O .past) τ.θ := by
  obtain ⟨T, c, e⟩ := g.collapse_connector hs ht hR hlt (hp _) (hp _)
  refine ⟨T, c, ?_⟩
  filter_upwards [h .future, h .past, e, t.good] with u a b tr hu
  refine clean continuous_tanh.neg continuous_const a b tr ?_
  intro z x y hz hx hy
  exact hu.recollapse L hz (pair y x) (by intro s; cases s; exact hx; exact hy)

end Setup
end

end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
