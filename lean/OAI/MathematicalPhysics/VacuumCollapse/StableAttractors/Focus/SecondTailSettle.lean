module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailPlacid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailCuspScene -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.UnitThrough -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Settling a placid logbook ([V] K evaluation)

See Placid for statements. We evaluate the regular plot at horizontal
parameter `a k` (a negative power of scale) and near zero vertically.

* `Held`: a plot with symbol bounds; evaluating it with Taylor
  information gives `drift` and, in a more delicate case where the
  Taylor coefficients have stronger bounds than the plot, `precise`.
* Apply drift to slots and regular metric. The regular fields before
  and after trim have matching Taylor coefficients, so the change due
  to trim even costs any scale power, including first vertical derivative.
* Apply `precise` to gap; drift to the ring for overall splitting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
noncomputable section

open Tail Veil ER Set Filter Topology

-- begin internal

section
open scoped Dominance
open Wedge Stem Gauge
open scoped Accelerate

/-! ### Taylor estimates -/

variable {K : Scale}
local notation "𝔓" => ℝ × ℝ
local notation "k" => K.val
local notation "e(" y ")" => (a k, y)

theorem a_shallow : Shallow K.g (a k) := by
  unfold Shallow a
  dominance only

theorem dial_shallow {x : ℋ ℝ} (hx : Ev (|x| ≤ |a k|)) : Shallow K.g (x, (0 : ℝ)) :=
  a_shallow.of_dom (.of_le (hx.mono fun h => by simpa [Prod.norm_def] using h))

theorem horizontal : Shallow K.g (a k, (0 : ℝ)) :=
  dial_shallow (Ev.all le_rfl)

theorem dial {x : ℋ ℝ} (hx : Ev (|x| ≤ a k)) : Shallow K.g (x, (0 : ℝ)) :=
  dial_shallow (hx.mono fun h => h.trans (le_abs_self _))

theorem deep (N : ℝ) : ∃ n : ℕ, K.g.Dom (a k ^ (n+1)) (k ^ N) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-4 * N)
  refine ⟨n, ?_⟩
  unfold a
  dominance only [hn]

section
variable {X F ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Axes X ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform bound on shallow plot. -/
def Held (K : Scale) (f : ℋ (𝔓 × X → F))
    (x : ℋ X) (d : ℋ (ι → ℝ)) (s : ℋ ℝ) : Prop :=
  ∀ e : ℋ (𝔓), Shallow K.g e → K.g.Sym ⊤ f (e, x) (Sum.elim 1 d) s

variable {f : ℋ (𝔓 × X → F)} {x : ℋ X} {d : ℋ (ι → ℝ)} {s b : ℋ ℝ}

/-- Quiet pure coefficients, not counting the constant. -/
def Stilled (f : ℋ (𝔓 × X → F)) (m : ℕ) : Prop :=
  ∀ z : Tick, z ≤ ⟨m, false⟩ → z ≠ 0 →
    Ev (∀ y, plotCoeff z (fun e => f (e, y)) = 0)

namespace Held

theorem unit (h : ∀ e : ℋ (𝔓), Shallow K.g e → K.g.Sym ⊤ f (e, x) 1 1) :
    Held K f x 1 1 := by simpa only [Held, Sum.elim_one_one] using h

variable [Fintype ι] (h : Held K f x d s)
include h

theorem along :
    K.g.Sym ⊤ (fun z => f (e(z.1), z.2)) (0, x) (Sum.elim 1 d) s := by
  have hp : K.g.Fits ⊤ (fun z => e(z.1)) ((0 : ℝ), x) (Sum.elim 1 d) 1 := by
    rw [← Sum.elim_one_one (α := Unit) (β := Unit)]
    exact (.prodMk (.const _) .fst_proj)
  exact (hp.prodMk .snd_proj).postSym (h _ horizontal)

omit [Fintype ι] in
theorem line (r : ℋ ℝ) (hr : Ev (|r| ≤ |a k|)) :
    K.g.Sym ⊤ f ((r, 0), x) (Sum.elim 1 d) s :=
  h _ (dial_shallow hr)

theorem offset {m} (hq : Stilled f m) (n : ℕ)
    (hs : K.g.Dom (a k ^ (n+1) * s) b)
    (ht : ∀ i < n, m ≤ i → K.g.Sym ⊤ (fun y => a k ^ (i+1) •
      plotCoeff ⟨i+1, false⟩ (fun e => f (e, y))) x d b) :
    K.g.Sym ⊤ (fun y => f (e(0), y) - f (0, y)) x d b := by
  have hw (i) (hi : i < n) : K.g.Sym ⊤ (fun y => a k ^ (i+1) •
      plotCoeff ⟨i+1, false⟩ (fun e => f (e, y))) x d b := by
    rcases le_or_gt m i with hmi | hmi
    · exact ht i hi hmi
    have hn : (⟨i+1, false⟩ : Tick) ≠ 0 := by
      simp [← Tick.le_zero, Tick.le_iff]
    refine Sym.zero.congr ((hq ⟨i+1, false⟩ ⟨hmi, le_rfl⟩ hn).mono fun hz => ?_)
    exact Eventually.of_forall fun y => by simp only [hz, smul_zero]
  have hb := (plot_value (n+1) h.line).mono hs
  refine (hb.add (Sym.sum (Finset.range n)
    (fun _ hi => hw _ (Finset.mem_range.mp hi)))).congr ?_
  exact Ev.all (Eventually.of_forall fun y => by
    beta_reduce; rw [plotPart, Finset.sum_range_succ', pow_zero, one_smul]
    rw [show (⟨0, false⟩ : Tick) = 0 from rfl, plotCoeff_origin]
    abel)

/-- If horizontal coefficients are quiet through order `m`, value drift
from the origin gains `m+1` powers of horizontal parameter. -/
theorem drift {m} (hq : Stilled f m) :
    K.g.Sym ⊤ (fun y => f (e(0), y) - f (0, y)) x d (a k ^ (m+1) * s) :=
  h.offset hq m .refl fun _ hi hmi => (hi.not_ge hmi).elim

/-- Later the gap itself has size `s` and each of its Taylor coefficients
has size `b`, a stronger weight. Precision can be described by the
two-component budget

  factor × b  +  any power × s.

Factor 1 for evaluated field + variation; horizontal parameter to the
`(m+1)` for evaluated field minus field at zero. -/
theorem precise {m} (hq : Stilled f m)
    (hs : Ev (0 ≤ s)) (hb : Ev (0 ≤ b))
    (ht : ∀ z : Tick, K.g.Sym ⊤ (fun y => plotCoeff z (fun e => f (e, y))) x d b)
    (N : ℝ) :
    K.g.Sym ⊤ (fun z => f (e(z.1), z.2)) (0, x) (Sum.elim 1 d)
      (b + k ^ N * s) (Mask.limit 1).left ∧
    K.g.Sym ⊤ (fun y => f (e(0), y) - f (0, y)) x d
      (a k ^ (m+1) * b + k ^ N * s) := by
  obtain ⟨n, hn⟩ := deep (K := K) N
  -- Expand deep enough that the remainder fits in the budget.
  let w (l : ℕ) : ℋ ℝ := a k ^ l * b + k ^ N * s
  have depth (l) : K.g.Dom (a k ^ (n+1) * s) (w l) := by
    unfold w
    unfold a at hn ⊢
    dominance only [hn, hs, hb]
  have term (i l : ℕ) (hi : l ≤ i) (p : Bool) : K.g.Sym ⊤ (fun y =>
      a k ^ i • plotCoeff ⟨i, p⟩ (fun e => f (e, y))) x d (w l) := by
    refine ((Sym.const Dom.refl).smul (ht _)).mono ?_
    unfold w a
    dominance only [hi, hs, hb]
  constructor
  · simpa only [w, pow_zero, one_mul] using
      plot_taylor_bound _ h.line (depth 0) fun t _ => term t.n 0 t.n.zero_le t.δ
  · exact h.offset hq n (depth (m+1)) fun _ _ hi => term _ _ (Nat.succ_le_succ hi) _

end Held

/-! ### Effect of trimming -/

/-- Trimmed regular field matches the book before trim to all orders
(tick coefficients: through first variation, each ordinary order).
Enjoys horizontal quiet through order `m`. -/
structure Matched (K : Scale) (m : ℕ) (B : ℋ (Book (X → F))) (f : ℋ (𝔓 × X → F))
    (x : ℋ X) : Prop where
  low : Held K (fun z => B.eval z.1 z.2) x 1 1
  high : Held K f x 1 1
  ok : Ev B.OK
  reg : Ev (∀ y, CAt ⊤ (fun e => f (e, y)) 0)
  agree (z : Tick) : Ev (∀ y, plotCoeff z (fun e => f (e, y)) = B z y)
  quiet (z : Tick) (_ : z ≤ ⟨m, false⟩) (_ : z ≠ 0) : Ev (B z = 0)

namespace Matched
variable [Fintype ι] {m : ℕ} {B : ℋ (Book (X → F))} (h : Matched K m B f x)
include h

theorem along :
    K.g.Sym ⊤ (fun z => f (e(z.1), z.2)) (0, x) 1 1 := by
  simpa only [Sum.elim_one_one] using h.high.along

theorem low_drift :
    K.g.Sym ⊤ (fun y => B.eval e(0) y - B.eval 0 y) x 1 (a k ^ (m+1)) := by
  simpa only [mul_one] using h.low.drift (m := m) fun z hz hn => by
    evt [h.ok, h.quiet z hz hn] with hok hq
    exact fun y => (Book.plotCoeff_eval_at hok z y).trans (congrFun hq y)

theorem drift (g : X → F) (hg : Ev (∀ y, f (0, y) = g y)) :
    K.g.Sym ⊤ (fun y => f (e(0), y) - g y) x 1 (a k ^ (m+1)) := by
  have hd := h.high.drift (m := m) fun z hz hn => by
    evt [h.agree z, h.quiet z hz hn] with ha hq
    exact fun y => (ha y).trans (congrFun hq y)
  simp only [mul_one] at hd
  refine hd.congr ?_
  evt [hg]
  exact Eventually.of_forall fun y => by simp only [hg]

theorem change (N : ℝ) :
    K.g.Sym ⊤ (fun z => f (e(z.1), z.2) - B.eval e(z.1) z.2)
      (0, x) 1 (k ^ N) (Mask.limit 1).left := by
  have hd : Held K (fun z => f z - B.eval z.1 z.2) x 1 1 :=
    fun _ he => (h.high _ he).sub (h.low _ he)
  obtain ⟨n, hn⟩ := deep (K := K) N
  rw [← Sum.elim_one_one]
  refine (plot_taylor_zero (n+1) hd.line ?_).mono (by simpa only [mul_one] using hn)
  intro z _ L
  evt [h.reg, h.ok, h.agree z] with hr hok ha
  have he (y) : plotCoeff z (fun e => f (e, y) - B.eval e y) = 0 := by
    rw [plotCoeff_sub _ (hr y) (Book.eval_c_at hok y), ha, Book.plotCoeff_eval_at hok, sub_self]
  simp [he]

end Matched
end

/-! ### Placid scrolls -/

variable {c : Source.Config} {j : Job c} {v : j.Venue} {pin : Bool} {s : ℋ (Scroll c)}

/-- Shorthand for using a placid scroll. -/
structure Peace (j : Job c) (v : j.Venue) (K : Scale) (pin : Bool)
    (s : ℋ (Scroll c)) : Prop extends Scroll.Placid j v K pin s where
  ground : Ground j

namespace Peace
open scoped EvRW Source.Config
variable (h : Peace j v K pin s)
include h

theorem score : Score j K.g univ s.toLogbook := h.packed.score h.ground

theorem tempo : Ev (Tempo j pin s.toLogbook) := h.rhythm.mono Scroll.Rhythm.tempo

theorem solved (z : Tick) : Ev (∀ i ≤ z, s.error j i = 0) :=
  ev_le (fun i _ => (h.trench i).error.mono fun h => funext fun _ => h trivial)

theorem asleep (z : Tick) (hz : z ≤ ⟨j.order, false⟩) (hn : z ≠ 0) :
    Ev (s.metric z = 0 ∧ s.slots z = 0 ∧ s.basement j z = 0) := by
  evt [h.quiet z hz hn] with he
  exact ⟨congrArg Chord.metric he, congrArg Chord.slots he, congrArg Chord.metric
    ((congrArg (fun q => q.under j) he).trans h.ground.under_zero)⟩

variable [c.Ready]

theorem metric (x : ℋ Pt) :
    Matched K j.order (s.basement j) (fun z => (s.high j z.1).metric z.2) x where
  low := .unit fun _ he => h.score.reg he.unit x (Ev.all trivial)
  high := .unit fun _ he => h.score.high.metric he (Ev.all trivial)
  ok := h.score.card.mono Scorecard.basement
  reg := h.score.card.mono fun hc y => (hc.high_metric y).left
  agree z := (h.score.card.and (h.solved z)).mono fun hc => hc.1.high_metric_tc hc.2
  quiet z hz hn := (h.asleep z hz hn).mono fun hc => hc.2.2

theorem slots (t : ℋ ℝ) :
    Matched K j.order s.slots (fun z => (s.high j z.1).slots z.2) t where
  low := .unit fun _ he => h.score.slots he.unit t (Ev.all trivial)
  high := .unit fun _ he => h.score.high.slots he (Ev.all trivial)
  ok := h.score.card.mono fun hc => hc.ok.slots
  reg := h.score.card.mono fun hc y => (hc.high_slots y).left
  agree z := (h.score.card.and (h.solved z)).mono fun hc => hc.1.high_slots_tc hc.2
  quiet z hz hn := (h.asleep z hz hn).mono fun hc => hc.2.1

/-! ### Gap and split -/

variable {x : ℋ Pt}

theorem stilled_gap :
    Stilled (fun z => s.toLogbook.gap j z.1 z.2) j.order := by
  intro z hz hn
  have hq : Ev (∀ t ≤ z, t ≠ 0 → s.chord t = 0) :=
    ev_quiet fun t ht => h.quiet t (ht.trans hz)
  evt [h.score.card, h.solved z, hq, h.asleep z hz hn] with hc hs hq ha
  exact fun y => by
    rw [hc.gap_tc hs, ((hc.readable z).cusp y).quiet hq, ite_eq_right hn, ha.1, ha.2.2]
    simp

theorem precise_gap (p : Point j x) (N : ℝ) :
    K.g.Sym ⊤ (fun z => s.gap j e(z.1) z.2) (0, x) (Sum.elim 1 (j.cost x))
      (j.ρ x ^ order c + k ^ N * j.ρ x ^ j.m) (Mask.limit 1).left ∧
    K.g.Sym ⊤ (s.gap j e(0) - Scroll.baseGap j) x (j.cost x)
      (j.drift k * j.ρ x ^ order c + k ^ N * j.ρ x ^ j.m) := by
  have hh : Held K (fun z => s.toLogbook.gap j z.1 z.2) x (j.cost x) (j.ρ x ^ j.m) :=
    fun _ he => h.score.gap he (Ev.all trivial) p
  have hp (r : ℝ) : Ev (0 ≤ j.ρ x ^ r) := p.pos.mono fun e => Real.rpow_nonneg e.le _
  have hc := hh.precise h.stilled_gap (hp _) (hp (order c))
    (fun z => h.score.tick_gap (h.solved z) (h.trench z) (Ev.all trivial) p) N
  exact ⟨hc.1, hc.2.congr (h.score.card.mono fun hc => by rw [← hc.start_gap]; exact .rfl)⟩

omit [c.Ready] in
theorem ring_drift :
    WSmooth K.g j.D univ (fun _ => j.drift k) j.m (s.ring j e(0) - s.ring j 0) := by
  refine of_pure h.ground ?_ ?_
  · exact h.score.card.mono fun hc _ hx =>
      sub_eq_zero.mpr ((hc.ring_below _ hx).trans (hc.ring_below _ hx).symm)
  intro x hx p
  have hh : Held K (fun z => s.ring j z.1 z.2) x (j.cost x) (j.ρ x ^ j.m) :=
    fun _ he => h.score.ring he hx p
  refine hh.drift (m := j.order) (fun z hz hn => ?_)
  evt [h.score.card, h.asleep z hz hn] with hc ha
  exact fun y => by rw [hc.ring_tc, ha.1, ha.2.2, sub_self]

theorem split : WSmooth K.g j.D univ (fun _ => j.drift k) j.m
    ((s.plot e(0)).metric - j.base.pull) := by
  have he : Ev ((s.plot e(0)).metric - j.base.pull =
      (s.ring j e(0) - s.ring j 0) + ((s.low j e(0)).metric - (s.low j 0).metric)) := by
    evt [h.score.card] with hc
    unfold Logbook.ring
    rw [hc.start, show j.chord.metric = j.base.pull from rfl]
    abel
  evrw [he]
  exact h.ring_drift.add (.of_regular fun _ _ => (h.metric _).low_drift)

/-! ### Settlement -/

theorem path : Pulse.Path j K s (s.high j) where
  tc z := by
    evt [h.score.card, h.solved z] with hc hs
    exact hc.high_column_tc hs
  sym _ _ hx := h.score.high.input_sym (dial hx) (Ev.all trivial)
  safe _ _ hx := h.score.high.input_safe (dial hx) (Ev.all trivial) _
  jacobian _ _ _ hx := h.score.high.jacobian (dial hx) (Ev.all trivial)

local notation "d(" y ")" => s.high j e(y)

theorem settled : Scroll.Settled j K pin s where
  path := h.path
  velocity t := by
    evt [h.score.concert.resolves horizontal] with hl
    simp only [Chord.ray]
    exact ((continuousAt_const.prodMk continuousAt_fst).eventually hl).mono fun z hz =>
      let hh := hz z.2 trivial
      ⟨hh.usable.valid, hh.usable.temporal, hh.velocity⟩
  profile _ := Ev.all (Chord.trim_profile ..)
  pose _ := Ev.all (congrFun (Chord.trim_pose ..))
  periodic := by
    evt [h.score.card, h.tempo, h.score.concert.resolves horizontal] with hc hp hl
    have hh := hp.high_periodic hc (.inr rfl)
      (fun t => hl.self_of_nhds t trivial)
    refine ⟨hh, fun x => ?_⟩
    change d(0).metric _ - (s.low j e(0)).metric _ = _
    rw [hh.metric, (hp.periodic hc (.inr rfl)).metric]
    rfl
  past he := by
    subst pin
    evt [h.score.card, h.tempo, h.score.concert.resolves horizontal] with hc hp hl
    refine Eventually.of_forall fun y => ?_
    have hh := hp.high_past (e := e(y)) hc
      (fun t _ => hl.self_of_nhds t trivial)
    refine ⟨fun t ht => by simpa only [add_zero] using! hh.slots ht, fun x hx => ?_⟩
    have hhi : d(y).metric x = d(0).metric x := by simpa using hh.metric hx
    have hlo : (s.low j e(y)).metric x = (s.low j e(0)).metric x :=
      sub_eq_zero.mp ((hp.past hc e(y)).metric x hx.le)
    exact ⟨hhi, congrArg₂ (· - ·) hhi hlo⟩
  smooth := Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr (h.score.high_slots horizontal)
  metric _ := (h.metric _).along
  slots _ := (h.slots _).along
  metric_drift _ := (h.metric _).drift _ (h.score.card.mono fun hc y =>
    congrArg (fun q => q.metric y) hc.high_origin)
  slot_drift _ := (h.slots _).drift _ (h.score.card.mono fun hc t =>
    congrArg (fun q => q.slots t) hc.high_origin)
  slot_change _ := (h.slots _).change
  change _ := (h.metric _).change
  track t := by
    have hn : 1 ≤ c.arity := by budget c []
    have ht := h.score.high.trace_change horizontal (t := t) (Ev.all trivial)
    rw [← h.ground.chord_play]
    simp only [Chord.ray]
    have hc : Continuous (fun z : Cfg.Trace c => (z.2.1.trunc hn, z.2.2.trunc hn)) := by
      unfold Tape.trunc; fun_prop
    have hu := ht.post hc.continuousAt
    have hp := hu.post continuousAt_fst
    have hq := hu.post continuousAt_snd
    exact ⟨hp, hq⟩
  split := h.split
  ring x hx := (Gauge.Fits.prodMk (.const _) .id).postSym
    (h.score.ring horizontal (Ev.all trivial) ⟨h.ground, hx⟩)
  under := h.score.card.mono fun hc _ => hc.below _
  base_gap _ hx := h.ground.base_gap ⟨h.ground, hx⟩
  gap _ hx N := (h.precise_gap ⟨h.ground, hx⟩ N).1
  gap_drift _ hx N := (h.precise_gap ⟨h.ground, hx⟩ N).2
  silent hs := by
    evt [h.score.card, hs] with hc hs
    intro y
    refine ⟨hc.high_silent hs _, ?_⟩
    change d(y).metric - (s.low j e(y)).metric = 0
    rw [hc.high_silent hs, hc.low_silent hs, sub_self]

end Peace
end

-- end internal

public section
variable {c : Source.Config}

namespace Scroll

-- begin internal

private theorem horizontal_eq {E : Type} [AddCommGroup E] [Module ℝ E]
    {f g : Book E} {a : ℝ} (h : ∀ t, t.δ = false → f t = g t) :
    f.eval (a, 0) = g.eval (a, 0) := by
  refine finsum_congr fun t => ?_
  cases ht : t.δ
  · rw [h t ht]
  · simp [Tick.mono, ht]

-- end internal

theorem floor_primal (s : Scroll c) (j : Job c) (a : ℝ) :
    s.primal.floor j (a, 0) = s.floor j (a, 0) := /-impl-/ by
  refine Prod.ext (horizontal_eq ?_) (Prod.ext (horizontal_eq ?_) (horizontal_eq ?_))
  all_goals intro t ht; simp [primal, ht]

/-- Evaluation with precise tail bounds. -/
theorem Placid.settled [c.Ready] {j : Job c} {v : Job.Venue j}
    {K : Scale} {pin} {s : ℋ (Scroll c)}
    (hs : Placid j v K pin s) (hg : Ground j) :
    Settled j K pin s := /-impl-/
  Peace.settled ⟨hs, hg⟩

end Scroll
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
