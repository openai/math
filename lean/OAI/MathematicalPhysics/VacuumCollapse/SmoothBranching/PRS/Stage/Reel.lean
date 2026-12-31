module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.StageTape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Low-order tracking and making the tapes

PRS I.D. We take solutions from the seam construction for an inner and
reverse outer trip, sharing a strip, and gauge-adjust both, obtaining
the tapes used as input for the placement of the inner pair of caps
and for the outer extension.

A readiness condition for the stationary anchor tape needed at high
order for the inner trip falls out of the final stationary plateau
of the outer trip.

Uniformity decisions:

* The order and anchor and paths are fixed.
* The strip (including collar width and gas support bound) is chosen.
* We can now take infinitesimal placement precisions and even slower
  paces. We can work with arbitrarily translated windows of the
  resulting tapes: each looks stationary at low order.
* How fast early-time convergence is at high order is not required to
  be uniform.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped DecArith RealArith

open Set Filter Sphere Ultra
open scoped Topology ContDiff FastInstances

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Notation] notation:50 x:51 " ⇒ₒ " a:51 => Near (𝓝 a) x
open scoped Stage.Notation

namespace Tape

/-! ## Windows -/

structure Values (w : Hy Pulse) (x : Hy (ℝ × ℝ)) (r : Radial) (y : ℝ) : Prop where
  q : w.q x ⇒ₒ r.q y
  k : w.k x ⇒ₒ r.k y
  R : w.R x ⇒ₒ r.R y
  l : w.l x ⇒ₒ r.l y
  P : w.P x ⇒ₒ r.P y

/-- Low orders near the stationary pair, at one (hyper) time. -/
structure Beat (W : Hy Tape) (S : Strip) (p : Pair) (t : Hy ℝ) : Prop where
  raw (i : Bool) {y₀ : ℝ} {y : Hy ℝ} : y₀ ∈ S.bulk → y ⇒ₒ y₀ →
    Values (W.raw i) (t, y) (p.shift i) y₀
  d (i : Bool) : (W.dial i).d t ⇒ₒ p.offset i
  a (i : Bool) : (W.dial i).a t ⇒ₒ 1
  a' (i : Bool) : (W.dial i).a' t ⇒ₒ 0
  b (i : Bool) : (W.dial i).b t ⇒ₒ -p.m i
  b' (i : Bool) : (W.dial i).b' t ⇒ₒ 0

/-- A ready tape whose phase is slow, and which at finite times
tracks one stationary model (fields and gauge as in `Beat`). -/
structure Freeze (W : Hy Tape) (S : Strip) (n : ℕ) (p : Pair) (θ : ℝ) : Prop where
  valid : p.Valid
  depth : ∀ i, p.m i + 10 ≤ S.depth
  ready : Ev (W.Ready S n)
  phase {s : ℝ} {t : Hy ℝ} : t ⇒ₒ s → W.phase t ⇒ₒ θ
  speed (t : Hy ℝ) : deriv W.phase t ⇒ₒ 0
  beat {s : ℝ} {t : Hy ℝ} : t ⇒ₒ s → Beat W S p t

/-- Input for placement of the inner effective core. -/
structure Inner (W : Hy Tape) (S : Strip) (n : ℕ) (P : ℝ → Pair) : Prop where
  ready : Ev (W.Ready S n)
  late : Ev (W.Late S (P 1))
  head : Ev (∃ α, 0 < α ∧ Joint (W.curl (P 0) α) S n)
  low (T : Hy ℝ) : ∃ θ ∈ Icc (0 : ℝ) 1, Freeze (W.window T) S n (P θ) θ
  stationary : Freeze (still (P 0) 0) S n (P 0) 0

/-- Gas confined near −1 in raw radial coordinate. -/
def Dark (W : Tape) (S : Strip) (t : ℝ) : Prop :=
  ∀ i, ∀ y ∈ S.bulk, 0.05 ≤ |y + 1| → ∀ u, (W.raw i).gas ((t, y), u) = 0

/-- Input for the outer extension. -/
structure Outer (W : Hy Tape) (S : Strip) (n : ℕ) (p₀ p₁ : Pair) : Prop where
  ready : Ev (W.Ready S n)
  late : Ev (W.Late S p₁)
  valid : p₀.Valid
  vacuum : ¬p₀.Live
  low {t : Hy ℝ} : Ev (t ≤ 0) → Beat W S p₀ t
  bound : Ev (∀ t ≤ 0, ∀ i, ∀ y ∈ S.bulk, |Pulse.dy (W.raw i).k (t, y)| ≤ 2)
  dark : Ev (∀ᶠ t in atBot, W.Dark S t)

end Tape

/-! ## Routes of stationary pairs -/

structure Route (P : ℝ → Pair) : Prop where
  valid : ∀ θ, (P θ).Valid
  smooth : ∀ θ, Pair.SmoothAt P θ

variable {S : Strip} {P : ℝ → Pair} {n : ℕ}

namespace Route

variable (h : Route P)
include h

lemma comp {f : ℝ → ℝ} (cf : ContDiff ℝ ∞ f) : Route (P ∘ f) :=
  ⟨fun _ => h.valid _, fun _ => (h.smooth _).comp cf.contDiffAt⟩

lemma m (i) : ContDiff ℝ ∞ (fun θ => (P θ).m i) :=
  contDiff_iff_contDiffAt.mpr fun _ => (h.smooth _).m i

lemma upper (θ i) {y} (hy : y ≤ 0.1) : y + (P θ).m i < (P θ).Y - (P θ).c (!i) :=
  lt_of_le_of_lt (add_le_add_left hy _) (Tape.bulk_top (h.valid θ) i)

lemma offset (i) : ContDiff ℝ ∞ (fun θ => (P θ).offset i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro θ
  have u := h.upper θ i (by norm_num : (0 : ℝ) ≤ 0.1)
  rw [zero_add] at u
  have v := h.valid θ
  have l : (P θ).c i < (P θ).m i :=
    lt_trans (by linarith only) (v.m_lower i)
  apply contDiffAt_infty.mpr
  intro n
  exact link
    (contDiffAt_id.prodMk (contDiffAt_infty.mp ((h.m i).contDiffAt (x := θ)) n))
    (((h.smooth θ).low n i _ u).regular (v.q_pos i _ l u).ne').R

lemma values {z y : Hy ℝ} {θ v : ℝ} (hz : z ⇒ₒ θ) (hy : y ⇒ₒ v) (u : v ≤ 0.1)
    (i : Bool) (t : Hy ℝ) :
    Tape.Values ((P z).shift i).pulse (t, y) ((P θ).shift i) v := by
  have m : (P z).m i ⇒ₒ (P θ).m i := hz.map_nhds (h.m i).continuous.continuousAt
  have off : (P z).offset i ⇒ₒ (P θ).offset i := hz.map_nhds (h.offset i).continuous.continuousAt
  have x := hz.prodMk (hy.add m)
  have r := (h.smooth θ).low 0 i _ (h.upper θ i u)
  have q := x.map_nhds r.q
  have l := x.map_nhds r.l
  exact ⟨q, x.map_nhds r.k, (x.map_nhds r.R).div off (Tape.offset_pos (h.valid θ) i).ne', l,
    (Near.const (1 : ℝ)).sub (q.mul l)⟩

lemma stationary {θ : ℝ} (r : (Tape.still (P θ) θ).Ready S n)
    (d : ∀ i, (P θ).m i + 10 ≤ S.depth) :
    Tape.Freeze (Tape.still (P θ) θ) S n (P θ) θ := by
  refine ⟨h.valid θ, d, ev_const.mpr r, fun _ => .const _, ?_, ?_⟩
  · intro t
    simp only [Tape.still, deriv_const']
    exact Near.const _
  · intro s t _
    refine ⟨?_, fun _ => .const _, fun _ => .const _, fun _ => .const _, fun _ => .const _,
      fun _ => .const _⟩
    exact fun i _ _ b hy => h.values (.const _) hy (b.2.trans r.strip.small).le i t

end Route

/-! ## From the seam solver, one trip -/

namespace Reel

open Loom
open Real (smoothTransition)

/-- Deep radial coordinate of the reference post. -/
def peg (S : Strip) : ℝ := -S.depth + 1

def feed (P : ℝ → Pair) : ℝ → Pair := P ∘ smoothTransition

@[simp] lemma feed_zero (P : ℝ → Pair) : feed P 0 = P 0 := by simp [feed]
@[simp] lemma feed_one (P : ℝ → Pair) : feed P 1 = P 1 := by simp [feed]

def start (S : Strip) (pace : ℝ) (w : Bool → Pulse) : Tape :=
  ⟨w, fun i => Loom.dial (w i) (peg S), fun t => smoothTransition (pace * t)⟩

structure Setup (P : ℝ → Pair) (S : Strip) (n : ℕ) : Prop where
  route : Route P
  strip : S.Valid
  depth : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ i, (P θ).m i + 10 ≤ S.depth
  order : 4 ≤ n

/-- One trip (`dir` true for inner, false for outer). -/
structure Run (P : ℝ → Pair) (S : Strip) (n : ℕ) (dir : Bool) (pace δ : ℝ) (W : Tape) :
    Prop extends Setup P S n where
  positive : 0 < pace
  precision : δ < 1
  track : Seam.Track (n + 1) dir S.depth S.η S.Z (feed P) pace δ W.raw
  phase : ∀ t, W.phase t = smoothTransition (pace * t)
  dial : ∀ i, W.dial i = Loom.dial (W.raw i) (peg S)

variable {dir : Bool}

lemma closed_bulk {y} (hy : y ∈ S.bulk) : y ∈ Icc (-S.depth) S.η :=
  ⟨hy.1.le, hy.2.le⟩

lemma Setup.peg_mem (h : Setup P S n) : peg S ∈ S.bulk :=
  ⟨lt_add_one _, by unfold peg; rarith [h.strip.depth, h.strip.pos]⟩

lemma Setup.deep (h : Setup P S n) {θ : ℝ} (b : θ ∈ Icc (0 : ℝ) 1) (i) :
    peg S + (P θ).m i ≤ -3.5 := by
  unfold peg
  darith [h.depth _ b i]

namespace Run

variable {pace δ : ℝ} {W : Tape} (h : Run P S n dir pace δ W)
include h

lemma wound : W.Wound (peg S) := by
  constructor <;> intro i t <;> rw [h.dial] <;> rfl

lemma range (t) : W.phase t ∈ Icc (0 : ℝ) 1 := by
  rw [h.phase]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma early {t} (l : t ≤ 0) : W.phase t = 0 := by
  rw [h.phase]
  exact Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h.positive.le l)

lemma valid (i t) {y} (b : y ∈ S.bulk) : Tape.At (n + 1) S.Z (W.raw i) (t, y) :=
  ⟨h.track.positive i t y (closed_bulk b), h.track.regular i t y (closed_bulk b),
    h.track.solves i t y (closed_bulk b), h.track.support i t y (closed_bulk b)⟩

lemma low (i t) {y} (b : y ∈ S.bulk) :
    Seam.Low (W.raw i) ((P (W.phase t)).shift i) t y δ := by
  rw [h.phase]
  exact h.track.low i t y (closed_bulk b)

lemma q (i t) {y} (b : y ∈ S.collar) : (W.raw i).q (t, y) ∈ Ioo 0 21 := by
  refine ⟨(h.track.collar i t y ⟨b.1.le, b.2.le⟩).1, ?_⟩
  let θ := W.phase t
  have v := h.route.valid θ
  have l : -6 ≤ y + (P θ).m i := by
    darith [b.1, h.strip.small, v.c_lower i, v.m_lower i]
  have u : ((P θ).shift i).q y < 20 :=
    (v.q_bound i _ l (h.route.upper θ i (b.2.trans h.strip.small).le)).2
  rarith [(abs_le.mp (h.low i t (h.strip.sub b)).q).2, h.precision, u]

lemma dry (i t) {y} (b : y ∈ S.bulk) (l : y + (P (W.phase t)).m i ≤ -3.5) :
    Loom.Dry (W.raw i) (n + 1) (t, y) := by
  let v := h.valid i t b
  rw [h.phase] at l
  exact ⟨by omega, v.regular, v.solves, v.positive, h.track.vacuum i t y (closed_bulk b) l⟩

lemma final_trace (i) :
    ∀ᶠ t in atTop, Tape.Trace (P 1) i (W.raw i) t (peg S) := by
  have e := h.track.late
  rw [feed_one] at e
  filter_upwards [e] with t ht
  exact Tape.trace (h.route.valid 1) (h.deep (right_mem_Icc.mpr zero_le_one) i)
    (ht i _ (closed_bulk h.peg_mem))

lemma post_of (i) {L U : ℝ} (p : 0 < L)
    (b : ∀ t, Loom.c (W.raw i) (peg S) t ∈ Icc L U) :
    Loom.Post (W.raw i) (peg S) (n + 1) :=
  ⟨fun t => h.dry i t h.peg_mem (h.deep (h.range t) i),
    ⟨_, (h.final_trace i).mono fun _ e => e.c⟩, ⟨L, U, p, b⟩,
    ((h.final_trace i).mono fun _ e => e.A).exists⟩

variable (post : ∀ i, Loom.Post (W.raw i) (peg S) (n + 1))
include post

lemma good (i) : (W.dial i).Good (n + 1) := by
  rw [h.dial]; exact (post i).good

lemma echo (i) : Echo (Loom.c (W.raw i) (peg S)) (W.dial i).d := by
  rw [h.dial]; exact (post i).echo

lemma late : W.Late S (P 1) := by
  have r := h.track.late
  rw [feed_one] at r
  have f : ∀ᶠ t in atTop, ∀ i, Tape.Trace (P 1) i (W.raw i) t (peg S) :=
    eventually_all.mpr h.final_trace
  have d : ∀ᶠ t in atTop, ∀ i, (W.dial i).d t = Loom.c (W.raw i) (peg S) t :=
    eventually_all.mpr fun i => (h.echo post i).late
  filter_upwards [r, f, d, eventually_ge_atTop (1 / pace)] with t r f d l
  have a (i) : (W.dial i).a t = 1 := by
    rw [h.wound.a, ← d, div_self ((h.good post i).d_ne _)]
  refine ⟨⟨fun i _ b => r i _ (closed_bulk b), fun i => (d i).trans (f i).c, a, ?_, ?_, ?_⟩, ?_⟩
  · intro i; rw [h.wound.a', a, (f i).e, sub_self, zero_mul]
  · intro i; rw [h.wound.b, (f i).b]
  · intro i; rw [h.wound.b', (f i).j]
  · rw [h.phase]; exact Real.smoothTransition.one_of_one_le ((div_le_iff₀' h.positive).mp l)

lemma foot (i t v)
    (b : W.back i t v ∈ S.bulk)
    (l : W.back i t v + (P (W.phase t)).m i ≤ -3.5) :
    (W.paint i).Same Pulse.flat (t, W.back i t v) (t, v) := by
  let y := W.back i t v
  have d : ∀ z ∈ uIcc (peg S) y, Loom.Dry (W.raw i) (n + 1) (t, z) := by
    intro z hz
    apply h.dry i t ((ordConnected_Ioo.uIcc_subset h.peg_mem b) hz)
    rcases le_max_iff.mp hz.2 with r|r
    · exact (add_le_add_left r _).trans (h.deep (h.range t) i)
    · exact (add_le_add_left r _).trans l
  have e := (post i).flat d
  rw [← h.dial] at e
  have g := h.good post i
  have tag : ((W.dial i).tag (t, y)).2 = v := by
    simp only [Dial.tag, y, Tape.back, add_sub_cancel_right, mul_div_cancel_right₀ _ (g.a_ne _)]
  refine (g.same (x := (t, y))).symm.trans (e.trans ?_)
  constructor <;> simp only [Pulse.flat, tag, implies_true]

lemma ready_of (small : ∀ i t,
    0.5 ≤ (W.dial i).a t ∧ ∀ v ∈ Icc (-4.1) (-3.9),
      W.back i t v ∈ Ioo (-S.depth) (-S.η) ∧
      W.back i t v + (P (W.phase t)).m i ≤ -3.5) :
    W.Ready S (n + 1) := by
  refine ⟨h.strip, h.order.trans (Nat.le_succ _), ?_, h.good post, ?_, h.range⟩
  · intro t
    refine ⟨fun i _ b => h.valid i t b, fun i => h.track.matching i t,
      fun i _ b => h.q i t b, fun i _ b => (h.track.collar i t _ ⟨b.1.le, b.2.le⟩).2,
      fun i => (small i t).1, ?_⟩
    intro i v b
    obtain ⟨d, l⟩ := (small i t).2 v b
    exact ⟨d, h.foot post i t v ⟨d.1, d.2.trans (by rarith [h.strip.pos])⟩ l⟩
  · have c : ContDiff ℝ ∞ W.phase :=
      via (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)) h.phase
    exact contDiff_infty.mp c _

lemma compactify (e : dir = true) (r : W.Ready S (n + 1))
    (a : (Tape.still (P 0) 0).Ready S (n + 1)) :
    ∃ α, 0 < α ∧ Tape.Joint (W.curl (P 0) α) S n := by
  obtain ⟨σ, p, q⟩ := h.track.early_high e
  rw [feed_zero] at q
  apply Tape.Head.compactify (σ := σ) (y := peg S)
  exact ⟨h.order, h.route.valid 0, p, h.peg_mem, h.deep (left_mem_Icc.mpr zero_le_one),
    r, a, h.echo post, h.wound,
    (eventually_le_atBot 0).mono fun _ l => h.early l,
    q.mono fun _ qt i _ b => qt i _ (closed_bulk b)⟩

omit post

lemma bound (vac : ¬(P 0).Live) :
    ∀ t ≤ 0, ∀ i, ∀ y ∈ S.bulk, |Pulse.dy (W.raw i).k (t, y)| ≤ 2 := by
  intro t l i y b
  have d := (h.low i t b).dk
  have e : ((P 0).shift i).k =ᶠ[𝓝 y] fun v => v + (P 0).m i + 1 := by
    filter_upwards [gt_mem_nhds (b.2.trans h.strip.small)] with v hv
    exact (((h.route.valid 0).vacuum vac i).2.2 _ (h.route.upper 0 i (le_of_lt hv))).k
  have dy := ((hasDerivAt_id' y).add_const ((P 0).m i)).add_const 1
  rw [h.early l, e.deriv_eq, dy.deriv] at d
  rw [abs_le] at d ⊢
  constructor <;> rarith [d.1, d.2, h.precision]

lemma dark (e : dir = false) (vac : ¬(P 0).Live) :
    ∀ᶠ t in atBot, W.Dark S t := by
  have d := h.track.early_vac e 0.05 (by norm_num)
  rw [feed_zero] at d
  filter_upwards [d] with t ht i y b l
  refine ht i y (closed_bulk b) ?_
  obtain ⟨c, m, -⟩ := (h.route.valid 0).vacuum vac i
  rwa [c, m, show y + -1 - -2 = y + 1 from by rarith]

end Run

end Reel

/-! ## Some near-standard calculus -/

lemma also {E : Type} [TopologicalSpace E] {x : Hy E} {a b : E}
    (h : x ⇒ₒ a) (e : a = b) : x ⇒ₒ b :=
  e ▸ h

lemma follows {x y d : Hy ℝ} {a : ℝ}
    (h : y ⇒ₒ a) (k : d ⇒ₒ 0) (e : Ev (|x - y| ≤ d)) : x ⇒ₒ a := by
  have l : x - y ⇒ₒ 0 := squeeze_zero_norm' e k.tendsto
  exact (also (l.add h) (zero_add _)).congr (.of_forall (sub_add_cancel _ _))

private lemma slope_point {f : ℝ → ℝ} {x y : ℝ}
    (h : ∀ z ∈ uIcc x y, DifferentiableAt ℝ f z) :
    ∃ z ∈ uIcc x y, f y = deriv f z * (y - x) + f x := by
  have aux (a b : ℝ) (l : a < b) (e : uIcc a b = uIcc x y) :
      ∃ z ∈ uIcc x y, deriv f z * (b - a) = f b - f a := by
    rw [uIcc_of_le l.le] at e
    rw [← e] at h ⊢
    obtain ⟨z, v, k⟩ := exists_deriv_eq_slope f l
      (fun _ b => (h _ b).continuousAt.continuousWithinAt)
      (fun _ b => (h _ (Ioo_subset_Icc_self b)).differentiableWithinAt)
    exact ⟨z, Ioo_subset_Icc_self v, (eq_div_iff (sub_pos.mpr l).ne').mp k⟩
  rcases lt_trichotomy x y with l|rfl|l
  · obtain ⟨z, v, k⟩ := aux x y l rfl
    exact ⟨z, v, by rarith [k]⟩
  · exact ⟨x, left_mem_uIcc, by simp⟩
  · obtain ⟨z, v, k⟩ := aux y x l (uIcc_comm ..)
    exact ⟨z, v, by rarith [k]⟩

lemma across {x y : Hy ℝ} {a d : ℝ} (f : Hy (ℝ → ℝ))
    (delta : y - x ⇒ₒ d) (h : f x ⇒ₒ a)
    (k : ∀ z : Hy ℝ, Ev (z ∈ uIcc x y) →
      Ev (DifferentiableAt ℝ f z) ∧ deriv f z ⇒ₒ 0) : f y ⇒ₒ a := by
  have df : Ev (∀ z ∈ uIcc x y, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun b => (k z b).1
  have m : Ev (∃ z ∈ uIcc x y, f y = deriv f z * (y - x) + f x) :=
    df.mono fun d => slope_point d
  obtain ⟨z, e⟩ := ev_exists.mp m
  exact (also (((k z e.left).2.mul delta).add h) (by simp)).congr (e.right.mono fun lt => lt.symm)

lemma ev_every {E : Type} [Finite E] {p : Hy (E → Prop)}
    (h : ∀ x : E, Ev (p x)) : Ev (∀ x, p x) :=
  eventually_all.mpr h

namespace Reel
open Ultra.Extensions

open Loom
open Real (smoothTransition)

private lemma transition_deriv (x : Hy ℝ) :
    ∃ a : ℝ, deriv smoothTransition x ⇒ₒ a := by
  have tri : Ev (x < 0 ∨ 1 < x ∨ x ∈ Icc 0 1) := .of_forall (by
    intro _
    rcases lt_or_ge x 0 with l|l
    · exact Or.inl l
    rcases lt_or_ge 1 x with u|u
    · exact Or.inr (.inl u)
    exact Or.inr (.inr ⟨l, u⟩))
  rw [ev_or, ev_or] at tri
  rcases tri with l|u|m
  · refine ⟨0, (Near.const _).congr (l.mono fun l => ?_)⟩
    have e : smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (gt_mem_nhds l).mono fun _ h => Real.smoothTransition.zero_of_nonpos (le_of_lt h)
    rw [e.deriv_eq, deriv_const]
  · refine ⟨0, (Near.const _).congr (u.mono fun u => ?_)⟩
    have e : smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (lt_mem_nhds u).mono fun _ h => Real.smoothTransition.one_of_one_le (le_of_lt h)
    rw [e.deriv_eq, deriv_const]
  · obtain ⟨z, _, h⟩ := isCompact_Icc.exists_near m
    have c : ContDiff ℝ 1 smoothTransition := Real.smoothTransition.contDiff (n := 1)
    exact ⟨_, h.map_nhds (c.continuous_deriv le_rfl).continuousAt⟩

/-! ## Infinitesimal precisions -/

structure Slow (P : ℝ → Pair) (S : Strip) (n : ℕ) (dir : Bool)
    (pace δ : Hy ℝ) (W : Hy Tape) : Prop where
  speed_zero : pace ⇒ₒ 0
  precision : δ ⇒ₒ 0
  run : Ev (Run P S n dir pace δ W)

namespace Slow

variable {dir : Bool} {pace δ : Hy ℝ} {W : Hy Tape}
variable (h : Slow P S n dir pace δ W)
include h

lemma setup : Setup P S n := ev_const.mp (h.run.mono fun r => r.toSetup)

lemma mark (t : Hy ℝ) : ∃ θ ∈ Icc (0 : ℝ) 1, W.phase t ⇒ₒ θ :=
  isCompact_Icc.exists_near (h.run.mono fun r => r.range t)

lemma speed (t : Hy ℝ) : deriv W.phase t ⇒ₒ 0 := by
  obtain ⟨a, l⟩ := transition_deriv (pace * t)
  refine (also (l.mul h.speed_zero) (mul_zero _)).congr (h.run.mono fun r => ?_)
  have c : ContDiff ℝ 1 smoothTransition := Real.smoothTransition.contDiff (n := 1)
  rw [funext r.phase]
  have m := ((c.differentiable (by simp) (pace * t)).hasDerivAt.comp t
    ((hasDerivAt_id' t).const_mul pace)).deriv
  rw [mul_one] at m
  exact m.symm

variable {t : Hy ℝ} {θ : ℝ}

lemma raw (m : W.phase t ⇒ₒ θ) (i : Bool) {y : Hy ℝ} {z : ℝ}
    (b : z ∈ S.bulk) (hy : y ⇒ₒ z) :
    Tape.Values (W.raw i) (t, y) ((P θ).shift i) z := by
  have r := h.setup.route.values m hy (b.2.trans h.setup.strip.small).le i t
  have e : Ev (Seam.Low (W.raw i) ((P (W.phase t)).shift i) t y δ) := by
    filter_upwards [h.run, hy.open isOpen_Ioo b] with _ r b using r.low i t b
  exact ⟨follows r.q h.precision (e.mono fun d => d.q),
    follows r.k h.precision (e.mono fun d => d.k),
    follows r.R h.precision (e.mono fun d => d.R),
    follows r.l h.precision (e.mono fun d => d.l),
    follows r.P h.precision (e.mono fun d => d.P)⟩

lemma trace (b : θ ∈ Icc (0 : ℝ) 1) (m : W.phase t ⇒ₒ θ) (i : Bool) :
    c (W.raw i) (peg S) t ⇒ₒ (P θ).offset i ∧
    e (W.raw i) (t, peg S) ⇒ₒ 1 ∧
    Loom.b (W.raw i) (t, peg S) ⇒ₒ -(P θ).m i ∧
    j (W.raw i) (t, peg S) ⇒ₒ 0 := by
  have r := h.raw m i h.setup.peg_mem (.const _)
  have v := h.setup.route.valid θ
  have g := Tape.trace (t := 0) v (h.setup.deep b i) (.refl ..)
  have βne : β ((P θ).shift i).pulse (0, peg S) ≠ 0 :=
    (inv_pos.mp (show 0 < c ((P θ).shift i).pulse (peg S) 0 by
      rw [g.c]; exact Tape.offset_pos v i)).ne'
  have p := (Near.const (2 : ℝ)).mul r.P
  exact ⟨also ((r.l.mul r.R).inv βne) g.c,
    also (r.k.add p) g.e, also ((Near.const (peg S)).add p) g.b,
    also (r.q.sub (p.mul (r.k.add r.P))) g.j⟩

lemma post : Ev (∀ i, Post (W.raw i) (peg S) (n + 1)) := by
  apply ev_every
  intro i
  have co := (h.setup.route.offset i).continuous.continuousOn (s := Icc (0 : ℝ) 1)
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) co
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) co
  obtain ⟨L, p, l⟩ := exists_between (Tape.offset_pos (h.setup.route.valid u) i)
  obtain ⟨U, r⟩ := exists_gt ((P v).offset i)
  have b : Ev (∀ t, c (W.raw i) (peg S) t ∈ Icc L U) := by
    apply ev_forall.mpr
    intro t
    obtain ⟨θ, z, m⟩ := h.mark t
    exact ((h.trace z m i).1.open isOpen_Ioo
      ⟨lt_of_lt_of_le l (hu z), lt_of_le_of_lt (hv z) r⟩).mono fun y => ⟨y.1.le, y.2.le⟩
  filter_upwards [h.run, b] with _ r b using r.post_of i p b

/-- Averaging has infinitesimal effect: derivative of `c` has
infinitesimal size using `Slow.trace` and `Loom.Post.dc`. -/
lemma echo (i : Bool) (t : Hy ℝ) :
    (W.dial i).d t - c (W.raw i) (peg S) t ⇒ₒ 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨a, b, l⟩ := exists_between p
  have small : Ev (∀ u, |(1 - e (W.raw i) (u, peg S)) * c (W.raw i) (peg S) u| ≤ a) := by
    apply ev_forall.mpr
    intro u
    obtain ⟨v, z, m⟩ := h.mark u
    have g := h.trace z m i
    have d := ((Near.const (1 : ℝ)).sub g.2.1).mul g.1
    exact (d.norm.ev_lt (.const a) (by simpa)).mono fun d => d.le
  filter_upwards [h.run, h.post, small] with _ r post s
  rw [dist_zero_right, Real.norm_eq_abs]
  exact lt_of_le_of_lt ((r.echo post i).slow (post i).dc s t) l

lemma beat (z : θ ∈ Icc (0 : ℝ) 1) (m : W.phase t ⇒ₒ θ) : Tape.Beat W S (P θ) t := by
  have tr := h.trace z m
  have d (i : Bool) : (W.dial i).d t ⇒ₒ (P θ).offset i :=
    (also ((h.echo i t).add (tr i).1) (zero_add _)).congr (.of_forall (sub_add_cancel ..))
  have a (i : Bool) : (W.dial i).a t ⇒ₒ 1 :=
    let ne := (Tape.offset_pos (h.setup.route.valid θ) i).ne'
    (also ((tr i).1.div (d i) ne) (div_self ne)).congr (h.run.mono fun r => (r.wound.a i t).symm)
  refine ⟨fun i _ _ b hy => h.raw m i b hy, d, a, ?_, ?_, ?_⟩
  · exact fun i => (also (((a i).sub (tr i).2.1).mul (a i)) (by simp)).congr
      (h.run.mono fun r => (r.wound.a' i t).symm)
  · exact fun i => (tr i).2.2.1.congr (h.run.mono fun r => (r.wound.b i t).symm)
  · exact fun i => (tr i).2.2.2.congr (h.run.mono fun r => (r.wound.b' i t).symm)

/-- The gauge tracking from `beat` puts central switch interval
in the deep vacuum collar: apply `Run.ready_of`. -/
lemma ready : Ev (W.Ready S (n + 1)) := by
  have small : Ev (∀ i t,
      0.5 ≤ (W.dial i).a t ∧ ∀ v ∈ Icc (-4.1) (-3.9),
        W.back i t v ∈ Ioo (-S.depth) (-S.η) ∧
        W.back i t v + (P (W.phase t)).m i ≤ -3.5) := by
    refine ev_every fun i => ev_forall.mpr fun t => ?_
    obtain ⟨θ, z, m⟩ := h.mark t
    have g := h.beat z m
    refine (((Near.const (0.5 : ℝ)).ev_lt (g.a i) (by norm_num)).mono fun l => l.le).and ?_
    refine ev_forall.mpr fun v => ev_imp.mpr fun b => ?_
    obtain ⟨y, ⟨l, u⟩, k⟩ := isCompact_Icc.exists_near b
    have y' := (k.mul (g.a i)).add (g.b i)
    have ym : (P (W.phase t)).m i ⇒ₒ (P θ).m i :=
      m.map_nhds (h.setup.route.m i).continuous.continuousAt
    let s := h.setup
    let p := s.route.valid θ
    exact (y'.open isOpen_Ioo
      ⟨by darith [l, s.depth θ z i], by darith [s.strip.small, u, p.c_lower i, p.m_lower i]⟩).and
      (((y'.add ym).ev_lt (.const _) (by darith [u])).mono fun l => l.le)
  filter_upwards [h.run, h.post, small] with _ r post s using r.ready_of post s

lemma ready_n : Ev (W.Ready S n) :=
  h.ready.mono fun r => r.mono h.setup.order (Nat.le_succ n)

lemma late : Ev (W.Late S (P 1)) := by
  filter_upwards [h.run, h.post] with _ r post using r.late post

lemma low (T : Hy ℝ) : ∃ θ ∈ Icc (0 : ℝ) 1,
    Tape.Freeze (W.window T) S n (P θ) θ := by
  obtain ⟨θ, z, m⟩ := h.mark T
  have ph {s : ℝ} {t : Hy ℝ} (ht : t ⇒ₒ s) : W.phase (t + T) ⇒ₒ θ := by
    have delta : t + T - T ⇒ₒ s := ht.congr (.of_forall (add_sub_cancel_right t T).symm)
    refine across W.phase delta m fun v _ => ⟨?_, h.speed v⟩
    exact h.ready.mono fun r => r.cd.differentiable r.cast_pos v
  refine ⟨θ, z, h.setup.route.valid θ, h.setup.depth θ z,
    h.ready_n.mono (fun r => r.window _), ph, ?_, ?_⟩
  · exact fun t => (h.speed (t + T)).congr (.of_forall (deriv_comp_add_const W.phase T t).symm)
  · intro s t ht
    have b := h.beat z (ph ht)
    refine ⟨?_, b.d, b.a, b.a', b.b, b.b'⟩
    intro i _ _ l k
    have v := b.raw i l k
    exact ⟨v.q, v.k, v.R, v.l, v.P⟩

lemma still : (Tape.still (P 1) 0).Ready S (n + 1) :=
  h.ready.and h.late |>.exists_point.elim fun _ r =>
    r.2.still_ready r.1 (h.setup.route.valid 1) (left_mem_Icc.mpr zero_le_one)

lemma outer (e : dir = false) (vac : ¬(P 0).Live) :
    Tape.Outer W S n (P 0) (P 1) := by
  refine ⟨h.ready_n, h.late, h.setup.route.valid 0, vac, ?_, h.run.mono (fun r => r.bound vac),
    h.run.mono (fun r => r.dark e vac)⟩
  intro t l
  apply h.beat (left_mem_Icc.mpr zero_le_one)
  exact (Near.const _).congr ((h.run.and l).mono fun r => (r.1.early r.2).symm)

lemma inner (e : dir = true) (a : (Tape.still (P 0) 0).Ready S (n + 1)) :
    Tape.Inner W S n P := by
  let s := h.setup
  refine ⟨h.ready_n, h.late, ?_, h.low, s.route.stationary
    (a.mono s.order (Nat.le_succ n)) (s.depth _ (left_mem_Icc.mpr zero_le_one))⟩
  filter_upwards [h.run, h.post, h.ready] with _ r post w using r.compactify post e w a

end Slow

/-! ## Making both trips -/

def Depth (P : ℝ → Pair) (B : ℝ) : Prop :=
  4 < B ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ i, (P θ).m i + 10 ≤ B

private lemma depth_exists (h : Route P) : ∃ B, Depth P B := by
  have side (i) : ∃ B, ∀ θ ∈ Icc (0 : ℝ) 1, (P θ).m i + 10 ≤ B := by
    obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      ((h.m i).continuous.add (continuous_const (y := (10 : ℝ)))).continuousOn
    exact ⟨_, fun _ b => hv b⟩
  obtain ⟨b, hb⟩ := side false
  obtain ⟨c, hc⟩ := side true
  refine ⟨max 5 (max b c), lt_max_of_lt_left (by norm_num), fun θ t i => ?_⟩
  apply le_max_of_le_right
  cases i
  · exact le_max_of_le_left (hb _ t)
  · exact le_max_of_le_right (hc _ t)

variable {B : ℝ} {dir : Bool}

private lemma restrict {η Z η' Z' pace δ : ℝ} {w : Bool → Pulse}
    (h : Seam.Track n dir B η Z P pace δ w)
    (a : η' ≤ η) (b : Z ≤ Z') : Seam.Track n dir B η' Z' P pace δ w := by
  have s := Icc_subset_Icc (le_refl (-B)) a
  exact {
    regular := fun _ _ _ l => h.regular _ _ _ (s l)
    positive := fun _ _ _ l => h.positive _ _ _ (s l)
    solves := fun _ _ _ l => h.solves _ _ _ (s l)
    support := fun _ _ _ l => (h.support _ _ _ (s l)).mono b
    matching := h.matching
    collar := fun i t _ l => by
      obtain ⟨q, f⟩ := h.collar i t _ (Icc_subset_Icc (neg_le_neg a) a l)
      exact ⟨q, fun _ k => f _ (k.trans a)⟩
    vacuum := fun _ _ _ l => h.vacuum _ _ _ (s l)
    low := fun _ _ _ l => h.low _ _ _ (s l)
    late := h.late.mono (fun _ r _ _ l => r _ _ (s l))
    early := fun _ p => (h.early _ p).mono (fun _ r _ _ l => r _ _ (s l))
    early_vac := fun e _ p => (h.early_vac e _ p).mono (fun _ r _ _ l => r _ _ (s l))
    early_high := fun e => by
      obtain ⟨σ, p, k⟩ := h.early_high e
      exact ⟨σ, p, k.mono fun _ r _ _ l => r _ _ (s l)⟩
  }

variable {test : Pair.Test} {G : ℝ → Pair} {T : ℝ} {f : ℝ → ℝ}

private lemma obtain_slow [Seam.API]
    (trip : Seam.Trip test G (n + 1) T dir (f ∘ smoothTransition))
    (h : Route (G ∘ f)) (hn : 4 ≤ n) (d : Depth (G ∘ f) B) :
    ∃ η ∈ Ioo (0 : ℝ) 0.1, ∃ Z, 0 < Z ∧ ∀ η' Z', 0 < η' → η' ≤ η → Z ≤ Z' →
      ∃ (pace δ : Hy ℝ) (W : Hy Tape), Slow (G ∘ f) ⟨B, η', Z'⟩ n dir pace δ W := by
  obtain ⟨η, i, Z, p, k⟩ := Seam.API.exists_track trip
    (show 1 ≤ B from le_trans (by norm_num) d.1.le)
  refine ⟨η, i, Z, p, fun η' Z' q a b => ?_⟩
  let S : Strip := ⟨B, η', Z'⟩
  have setup : Setup (G ∘ f) S n :=
    ⟨h, ⟨d.1, q, lt_of_le_of_lt a i.2, lt_of_lt_of_le p b⟩, d.2, hn⟩
  obtain ⟨δ, e⟩ := exists_near (𝓝[>] (0 : ℝ))
  have ev : Ev (∃ pace, ∃ W, |pace| ≤ δ ∧ Run (G ∘ f) S n dir pace δ W) := by
    filter_upwards [e.mem_of_within, e.of_within.mem (gt_mem_nhds zero_lt_one)] with _ pos lt
    obtain ⟨pace, ⟨w, r⟩, l, u⟩ := ((k δ pos).and (Ioo_mem_nhdsGT pos)).exists
    exact ⟨pace, start S pace w, (abs_of_pos l).le.trans u.le,
      setup, l, lt, restrict r a b, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨pace, g⟩ := ev_exists.mp ev
  obtain ⟨W, g⟩ := ev_exists.mp g
  exact ⟨pace, δ, W, squeeze_zero_norm' g.left e.of_within.tendsto, e.of_within, g.right⟩

/-- Make both tapes; `f` is a smooth map taking 0 to the anchor and
1 to the vacuum. We keep the freedom of choosing it, e.g., so as to
allow an interval of stationary vacuum. -/
lemma supply [Seam.API] (columns : Seam.ColumnsGood test)
    (stair : Pair.Stair test G)
    (pos : 0 < T) (anchor : (G T).Distinguished test)
    (hn : 4 ≤ n) (small : ∀ i, (G T).Small i (n + 21))
    (c : ContDiff ℝ ∞ f) (left : f 0 = T) (right : f 1 = 0) :
    ∃ (S : Strip) (U V : Hy Tape),
      Tape.Inner U S n (G ∘ f) ∧ Tape.Outer V S n (G 0) (G T) := by
  have route : Route G := ⟨stair.valid, stair.smooth⟩
  obtain ⟨B, d⟩ := depth_exists (route.comp c)
  have trip (dir : Bool) (g : ℝ → ℝ) (cg : ContDiff ℝ ∞ g)
      (l : g 0 = if dir then T else 0) (r : g 1 = if dir then 0 else T) :
      Seam.Trip test G (n + 1) T dir (g ∘ smoothTransition) := by
    refine ⟨columns, stair, by omega, pos, anchor, small, cg.comp Real.smoothTransition.contDiff, ?_, ?_⟩
    · intro _ le; rwa [Function.comp_apply, Real.smoothTransition.zero_of_nonpos le]
    · intro _ le; rwa [Function.comp_apply, Real.smoothTransition.one_of_one_le le]
  let g t := f (1 - t)
  have l : g 0 = 0 := by simpa [g]
  have r : g 1 = T := by simpa [g]
  have cg : ContDiff ℝ ∞ g := c.comp (contDiff_const.sub contDiff_id)
  have dg : Depth (G ∘ g) B :=
    ⟨d.1, fun θ b => d.2 (1 - θ) ⟨by rarith [b.2], by rarith [b.1]⟩⟩
  obtain ⟨η, i, Z, _, u⟩ := obtain_slow (trip true f c left right) (route.comp c) hn d
  obtain ⟨η', i', Z', _, v⟩ := obtain_slow (trip false g cg l r) (route.comp cg) hn dg
  have p : 0 < min η η' := lt_min i.1 i'.1
  obtain ⟨_, _, U, u⟩ := u _ (max Z Z') p (min_le_left ..) (le_max_left ..)
  obtain ⟨_, _, V, v⟩ := v _ (max Z Z') p (min_le_right ..) (le_max_right ..)
  refine ⟨_, U, V, u.inner rfl ?_, ?_⟩
  · rw [show (G ∘ f) 0 = (G ∘ g) 1 from congrArg G (left.trans r.symm)]
    exact v.still
  · have e : (G ∘ g) 0 = G 0 := congrArg G l
    rw [← e, ← show (G ∘ g) 1 = G T from congrArg G r]
    apply v.outer rfl
    rw [e, stair.live]
    exact lt_irrefl _

end Reel

/-! ## Recentering limits -/

namespace Tape

namespace Beat

variable {W : Hy Tape} {p : Pair} {t : Hy ℝ} {i : Bool}

lemma edge (h : Beat W S p t) (i : Bool) {y : Hy ℝ} {z : ℝ} (k : y ⇒ₒ z) :
    ((W.dial i).tag (t, y)).2 ⇒ₒ z + p.m i :=
  also ((k.sub (h.b i)).div (h.a i) one_ne_zero) (by simp)

lemma back (h : Beat W S p t) (i : Bool) {v : Hy ℝ} {z : ℝ} (k : v ⇒ₒ z) :
    W.back i t v ⇒ₒ z - p.m i :=
  also ((k.mul (h.a i)).add (h.b i)) (by rarith)

lemma σ (h : Beat W S p t) (hp : p.Valid) (i : Bool) {s : ℝ} (k : t ⇒ₒ s) :
    (W.dial i).σ t ⇒ₒ s - Real.log (p.offset i) := by
  exact k.sub ((h.d i).map_nhds (Real.continuousAt_log (offset_pos hp i).ne'))

lemma paint (h : Beat W S p t) (hp : p.Valid) (i : Bool) {y : Hy ℝ} {z : ℝ}
    (b : z ∈ S.bulk) (k : y ⇒ₒ z) :
    Values (W.paint i) (t, y) (p.rad i) (z + p.m i) := by
  have r := h.raw i b k
  have a := h.a i
  have q := ((r.q.sub (h.b' i)).sub ((h.edge i k).mul (h.a' i))).div a one_ne_zero
  have k' := (r.k.add ((h.a' i).div a one_ne_zero)).div a one_ne_zero
  exact ⟨also (q.div a one_ne_zero) (by simp [Pair.shift]),
    also k' (by simp [Pair.shift]),
    also ((h.d i).mul r.R) (mul_div_cancel₀ _ (offset_pos hp i).ne'),
    also (a.mul r.l) (one_mul _), also (r.P.div a one_ne_zero) (div_one _)⟩

private lemma values_eq {g g' : Hy Pulse} {x x' : Hy (ℝ × ℝ)} {r : Radial} {z}
    (h : Values g x r z) (e : Ev (g'.Same g x' x)) : Values g' x' r z :=
  ⟨h.q.congr (e.mono fun r => r.q_eq.symm), h.k.congr (e.mono fun r => r.k_eq.symm),
    h.R.congr (e.mono fun r => r.R_eq.symm), h.l.congr (e.mono fun r => r.l_eq.symm),
    h.P.congr (e.mono fun r => r.P_eq.symm)⟩

lemma center (h : Beat W S p t) (hp : p.Valid) (ready : Ev (W.Ready S n))
    (deep : p.m i + 4.1 ≤ S.depth) {v : Hy ℝ} {z : ℝ} (k : v ⇒ₒ z)
    (u : z - p.m i < S.η) :
    Values (W.center i) ((W.dial i).σ t, v) (p.rad i) z := by
  by_cases b : -4.1 < z
  · have r := h.paint hp i ⟨by rarith [deep, b], u⟩ (h.back i k)
    rw [sub_add_cancel] at r
    apply values_eq r
    filter_upwards [ready, k.mem (lt_mem_nhds b)] with _ r l
    rw [← r.tag_back]
    apply r.painted
    rw [r.tag_back]
    exact le_of_lt l
  · have l : z < -3.9 := lt_of_le_of_lt (le_of_not_gt b) (by norm_num)
    have ne : z ≠ 0 := (l.trans (by norm_num)).ne
    have e : (p.rad i).pulse.Same Pulse.flat (0, z) (0, z) :=
      (hp.core i z (l.le.trans (by norm_num))).pulse_same ne
    have a : Values Pulse.flat (0, v) (p.rad i) z :=
      ⟨also (((k.pow 2).add ((Near.const (2 : ℝ)).mul k)).neg.div
        (.const (2 : ℝ)) (by norm_num)) e.q_eq.symm,
        also (k.add (.const (1 : ℝ))) e.k_eq.symm, also k.neg e.R_eq.symm,
        also ((Near.const (-1 : ℝ)).div k ne) e.l_eq.symm,
        also (k.neg.div (.const (2 : ℝ)) (by norm_num)) e.P_eq.symm⟩
    apply values_eq a
    filter_upwards [ready, k.mem (gt_mem_nhds l)] with _ r l
    exact (r.floor i (le_of_lt l)).trans ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

end Beat

namespace Freeze

variable {W : Hy Tape} {p : Pair} {θ : ℝ} {i : Bool} (h : Freeze W S n p θ)
include h

lemma strip : S.Valid := ev_const.mp (h.ready.mono fun r => r.strip)

lemma order : 4 ≤ n := ev_const.mp (h.ready.mono fun r => r.order)

lemma range : θ ∈ Icc (0 : ℝ) 1 :=
  (h.phase (.const (0 : ℝ))).closed isClosed_Icc (h.ready.mono fun r => r.range 0)

lemma time (i : Bool) {s : Hy ℝ} {a : ℝ} (k : s ⇒ₒ a) :
    (W.dial i).time s ⇒ₒ a + Real.log (p.offset i) := by
  have u (b : ℝ) := (h.beat (.const b)).σ h.valid i (.const b)
  apply tendsto_order.mpr
  constructor
  · intro b l
    filter_upwards [h.ready, (u b).ev_lt k (by rarith [l])] with _ r l
    apply (r.good i).strictMono.lt_iff_lt.mp
    rwa [(r.good i).σ_time]
  · intro b l
    filter_upwards [h.ready, k.ev_lt (u b) (by rarith [l])] with _ r l
    apply (r.good i).strictMono.lt_iff_lt.mp
    rwa [(r.good i).σ_time]

variable {x : Hy (ℝ × ℝ)} {y : ℝ × ℝ}

lemma zone (k : x ⇒ₒ y) (b : y.2 - p.m i < S.η) : Ev (x ∈ W.zone i S) :=
  ((h.beat (h.time i k.fst)).back i k.snd).ev_lt (.const S.η) b

/-- Tracking the stationary radial fields in central coordinates. -/
lemma center (k : x ⇒ₒ y) (b : y.2 - p.m i < S.η) :
    Values (W.center i) x (p.rad i) y.2 := by
  apply Beat.values_eq ((h.beat (h.time i k.fst)).center h.valid h.ready
    (by darith [h.depth i]) k.snd b)
  filter_upwards [h.ready] with _ r
  rw [(r.good i).σ_time]
  exact .refl ..

end Freeze

end Tape

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage
