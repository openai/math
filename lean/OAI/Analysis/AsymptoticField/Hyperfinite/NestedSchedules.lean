module

public import OAI.Analysis.AsymptoticField.Hyperfinite.TraversalWords
public import OAI.Analysis.AsymptoticField.Hyperfinite.ScheduleSignatures
public import OAI.Analysis.AsymptoticField.Hyperfinite.TimelineDefs
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.List
import OAI.Analysis.AsymptoticField.Hyperfinite.Basic

/-!
# Schedules along a spine

The family of depth comparisons. Node spacing (levels spanned by a
short-vs-long comparison) is constant, all durations on a controlled
range, and schedules at each comparison fit under the same cap on
relative depth. Consequently the whole joined-up traversal goes deep
but incurs low time costs, and only local comparisons have to be made,
in coordinates adapted to that depth.

* Interface for duration costs (`Performs`).
* Spine data and schedule laws (`Loom`, `Valid`, `Laws`).
* API for running schedules (`runs`, `Performs`).
-/

open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Hyperfinite.Hyper
open Excursion

variable {α : Type}

def timeH (W : Schedule α) : Hyper ℝ := ⌜((↧W).map Evt.dur).sum⌝

variable [Scale]

def time (W : Schedule α) : 𝓡 := W.timeH.col

/-- A slow positive time with norm at least the target tick. -/
structure LiveTime (r : ℝ) (t : Hyper ℝ) : Prop where
  pos : 0 < t
  slow : t.Slow
  le : r ≤ ‖t.col‖

def KeepsTime (r : ℝ) (W : Schedule α) : Prop :=
  ∀ x ∈ W, LiveTime r x.dur

/-- Hits full time scale; keeps total time well calibrated. -/
def Chimes (W : Schedule α) : Prop :=
  ∃ x ∈ W, ‖x.dur.col‖ = 1

/-- Can be run with these physical times (or rescale everything at once externally). -/
structure Performs (W : Schedule α) (r : ℝ) : Prop where
  keeps : KeepsTime r W
  small : W.length.Small
  chimes : Chimes W
  min : 0 < r

end Hyperfinite.Hyper

namespace Hyperfinite.Excursion

open AsymptoticField

/-- Description of the spine of comparisons indexed by remaining steps
(`passes` at the shallow end, zero at the deep end). -/
structure Loom where
  d : Drum
  stencil : Stencil
  h : Schedule ℕ
  k : Schedule ℕ
  passes : ℕ

namespace Loom

variable (L : Loom)

/-- Tiny loop: helps ensure definite total time. -/
def anchor : Schedule Spot := L.d.w.sky Hyper.nil 1

/-- One comparison's length in Single steps. -/
def span := L.d.w.d * L.d.N

def steps (t : ℕ) := Hyper.std t * L.span

def height := L.steps L.passes

/-- Straight stem of length `t` comparisons. -/
def stem (t : ℕ) : Hyper (List Ang) :=
  ⌜List.replicate ↧(L.steps t) 0⌝

/-- Maximum depth allowance (exclusive) for the whole spine. -/
def cap := L.height + L.d.cap

/-- Short launch loop at a node. -/
def short : ℕ → Schedule Spot
  | 0 => L.anchor
  | t + 1 => L.d.w.series (short t) L.h 0 ++ L.anchor

/-- The long comparison schedule at node t+1 starts at relative depth
`span` with the launch loop of node t, then runs `join`. -/
def join (t : ℕ) : Schedule Spot :=
  ((L.d.w.opened (L.short t) L.d.N).drop (L.short t).length ++
    L.d.w.series (L.short t) L.k 0) ++ L.anchor

/-- Child loop coded in shallower addressing. -/
def graft (t : ℕ) : Schedule Spot := (L.short t).prependAll (L.stem 1)

def long (t : ℕ) : Schedule Spot := L.graft t ++ L.join t

/-- Deviation of long schedule from short, oriented for deepening. -/
def correction (t : ℕ) : Schedule Spot := L.short (t + 1) ++ (L.long t).back

/-- Full path up from deepest point. -/
def deep : ℕ → Schedule Spot
  | 0 => L.short 0
  | t + 1 => (deep t).prependAll (L.stem 1) ++ L.join t

/-- Winding after one comparison. -/
def turnsH := L.d.w.m.ipow L.span

variable [Scale]

def turns := ‖L.turnsH.colNat‖

def tick := (L.turns ^ 4)⁻¹

structure Valid (α σ : Hyper ℝ) : Prop where
  passes : 0 < L.passes
  room : (8 * (Hyper.std L.passes + 1)) * L.d.j ≤ L.d.N
  drum : L.d.Valid
  stencil : L.stencil.Valid L.d.j (L.d.alphabet α σ).neg (L.d.alphabet α σ).nonneg
  peels : Peels L.d.j L.d.N L.stencil L.h L.k

/-- The version of the correction built from closed schedules.
No opening through the leftmost descent, no anchors appended. -/
def closed (t : ℕ) : Schedule Spot :=
  L.d.w.series (L.short t) (L.h ++ (L.d.N.unit ++ L.k).back) 0

/-- Lookahead needed beyond the deeper end of a comparison. -/
def look := L.d.w.d * ((Hyper.std L.passes * 2 + 1) * L.d.j)

/-- Facts about the schedules of a valid loom. In particular:
`symmetrize`, action equivalence of long schedule (including launch loop)
with a closed-loop version exhibiting full cyclic symmetry; `same`,
variant including signed cancellations for the discrepancy; and
tight depth budgets (`upper_short`, `upper_join`). -/
structure Laws : Prop where
  span_pos : 0 < L.span
  cap : (L.d.w.m.ipow L.cap).Poly
  turns_lt : 1 < L.turns
  turns_steps (t : ℕ) : ‖(L.d.w.m.ipow (L.steps t)).colNat‖ = L.turns ^ t
  turns_cap : ‖(L.d.w.m.ipow L.cap).colNat‖ = L.turns ^ L.passes * L.turns ^ 3
  turns_drum : ‖(L.d.w.m.ipow L.d.cap).colNat‖ = L.turns ^ 3
  look_le : 4 * L.look ≤ L.span
  upper_short {t} (ht : t ≤ L.passes) : (L.short t).UpperDepth L.look
  upper_join {t} (ht : t < L.passes) : (L.join t).UpperDepth (L.span + L.look)
  symmetrize {t} (ht : t < L.passes) :
    ∃ V : Schedule Spot,
      L.d.Fits V ∧ L.d.w.Sym V ∧
      ∀ {X I : Type} (a : Action Spot X I), a.allowed = L.d.allowed →
        a.Laws → a.Same (L.long t) V
  child {t} (ht : t ≤ L.passes) : L.d.Child (L.short t)
  short {t} (ht : t ≤ L.passes) :
    L.d.Fits (L.short t) ∧ (L.short t).Performs L.tick ∧
    (L.short t).Trace .nil .nil
  join {t} (ht : t < L.passes) :
    L.d.Fits (L.join t) ∧ (L.join t).Performs L.tick ∧
    (L.join t).Trace (L.stem 1) .nil
  graft {t} (ht : t < L.passes) :
    L.d.Fits (L.graft t) ∧ (L.graft t).Performs L.tick ∧
    (L.graft t).Trace (L.stem 1) (L.stem 1)
  deep {t} (ht : t ≤ L.passes) :
    (L.deep t).UpperDepth (L.steps t + L.d.cap) ∧ (L.deep t).Performs L.tick ∧
    (L.deep t).Trace (L.stem t) .nil
  same {X I : Type} (a : Action Spot X I) (ha : a.allowed = L.d.allowed)
    (h : a.Laws) {t} (ht : t < L.passes) :
    a.Same (L.correction t) (L.closed t)

omit [Scale]

@[simp] lemma steps_one : L.steps 1 = L.span := one_mul _

@[simp] lemma length_stem (t) : (L.stem t).length = L.steps t := by transfer i; simp

@[simp] lemma steps_zero : L.steps 0 = 0 := zero_mul _

lemma steps_add (i j) : L.steps (i + j) = L.steps i + L.steps j := by
  transfer t; simp [add_mul]

lemma steps_succ (i) : L.steps (i + 1) = L.steps i + L.span := by
  rw [steps_add, steps_one]

lemma steps_le {i j} (h : i ≤ j) : L.steps i ≤ L.steps j := by
  transfer t; exact Nat.mul_le_mul_right _ h

lemma steps_cap {i} (h : i ≤ L.passes) : L.steps i ≤ L.cap :=
  (L.steps_le h).trans (by unfold cap height; transfer t; exact Nat.le_add_right ..)

lemma dcap_le : L.d.cap ≤ L.cap := by
  transfer t; exact Nat.le_add_left ..

@[simp] lemma stem_zero : L.stem 0 = .nil := by transfer t; simp

lemma stem_add (i j) : L.stem (i + j) = L.stem i ++ L.stem j := by
  simp only [stem, steps_add]
  transfer t; exact List.replicate_add ..

end Loom

end Hyperfinite.Excursion

/-! ## Running a schedule in physical time

Timeline starts at 0; each event takes exactly its listed duration.
The hypothesis `Performs` carries the uniform time-width guarantee
and the total budget (sharp norm 1).
-/

namespace Hyperfinite.Hyper
open Excursion

variable {α : Type}

variable [Scale] {W U : Schedule α} {r : ℝ}

lemma Chimes.right (h : Chimes U) : Chimes (W ++ U) := by
  obtain ⟨x, hx, eq⟩ := h
  exact ⟨_, mem_append.mpr (.inr hx), eq⟩

lemma KeepsTime.append (h : KeepsTime r W) (k : KeepsTime r U) : KeepsTime r (W ++ U) :=
  fun x hx => (mem_append.mp hx).elim (h x) (k x)

lemma KeepsTime.drop (h : KeepsTime r W) (n) : KeepsTime r (W.drop n) :=
  fun x hx => h x (by transfer i [hx]; exact List.mem_of_mem_drop hx)

private lemma KeepsTime.clock (h : KeepsTime r W) (s : W.length.Small) :
    W.timeH.Slow ∧ ∀ e ∈ W, e.dur ≤ W.timeH := by
  have hp x hx := (h x hx).pos.le
  have ge : ∀ e ∈ W, e.dur ≤ W.timeH := by
    transfer i [hp]
    exact fun x hx => List.single_le_sum (by simpa) _ (List.mem_map_of_mem hx)
  refine ⟨?_, ge⟩
  by_cases he : W = nil
  · rw [he, show (nil : Schedule α).timeH = 0 by transfer i; simp]
    exact slow_zero
  obtain ⟨a, ha, hi⟩ : ∃ a ∈ W, ∀ e ∈ W, e.dur ≤ a.dur := exists_list_max he (.std Evt.dur)
  refine (s.slow.mul (h a ha).slow).of_le ((hp a ha).trans (ge a ha)) ?_
  transfer i [hi]
  simpa using List.sum_le_length_nsmul ((W.seq i).map Evt.dur) (a.seq i).dur (by simpa)

omit [Scale] in
lemma timeH_append (W U : Schedule α) : (W ++ U).timeH = W.timeH + U.timeH := by
  transfer i; simp

lemma time_append (hw : W.timeH.Slow) (hu : U.timeH.Slow) :
    (W ++ U).time = W.time + U.time := by
  unfold time; rw [timeH_append]; exact hw.moderate.col_add hu.moderate

@[simp] lemma time_nil : (nil : Schedule α).time = 0 := by
  rw [time, show timeH (nil : Schedule α) = 0 by transfer i; simp, col_zero]

namespace Performs
variable (h : W.Performs r)
include h

lemma upper {e} (he : e ∈ W) : e.dur.Slow := (h.keeps _ he).slow

lemma lower {e} (he : e ∈ W) : r ≤ ‖e.dur.col‖ := (h.keeps _ he).le

lemma positive {e} (he : e ∈ W) : 0 < e.dur.col :=
  lt_of_le_of_ne ((h.upper he).moderate.col_nonneg (h.keeps _ he).pos.le)
    (Ne.symm (norm_pos_iff.mp (h.min.trans_le (h.lower he))))

lemma pos : 0 < W.length := by
  obtain ⟨x, hx, _⟩ := h.chimes
  transfer i [hx]; exact List.length_pos_of_mem hx

lemma slow : W.timeH.Slow := (h.keeps.clock h.small).1

lemma norm : ‖W.time‖ = 1 := by
  obtain ⟨x, hx, eq⟩ := h.chimes
  have le := (h.upper hx).moderate.col_le h.slow.moderate ((h.keeps.clock h.small).2 x hx)
  exact le_antisymm h.slow.norm_col (eq ▸ norm_mono (h.positive hx).le le)

lemma time_pos : 0 < W.time := by
  obtain ⟨x, hx, _⟩ := h.chimes
  exact (h.positive hx).trans_le
    ((h.upper hx).moderate.col_le h.slow.moderate ((h.keeps.clock h.small).2 x hx))

lemma slow_take (i) : (W.take i).timeH.Slow :=
  (KeepsTime.clock (fun _ hx => h.keeps _ (by transfer j [hx]; exact List.mem_of_mem_take hx))
    (h.small.mono (by transfer j; simp))).1

lemma time_step [Inhabited α] {i} (hi : i < W.length) :
    (W.take (i + 1)).time = (W.take i).time + (W.get i).dur.col := by
  unfold time
  rw [← (h.slow_take _).moderate.col_add (h.upper (get_mem hi)).moderate]
  rw [take_succ hi, timeH_append, show ((W.get i).pureList).timeH = (W.get i).dur by
    transfer j; simp]

lemma steps [Inhabited α] (i) (hi : i < W.length) :
    (W.take i).time < (W.take (i + 1)).time := by
  rw [h.time_step hi]; exact lt_add_of_pos_right _ (h.positive (get_mem hi))

lemma ni : NearlyInternalOn (fun i => (W.take i).time) (Set.Iic W.length) := by
  apply NearlyInternalOn.hcol
  · ni_hyper
  · intro i _; exact (h.slow_take i).moderate

end Performs

theorem timeline_nonempty_run : Nonempty Timeline := by
  refine ⟨1, colNat, zero_lt_one, ?_, ?_⟩
  · exact NearlyInternalOn.colNat NearlyInternalOn.id (fun _ hi => (small_one.mono hi).poly)
  · intro i hi
    have : i = 0 := by transfer j [hi]; omega
    simp [this]

variable [Inhabited α]

open Classical in
/-- Timeline for the given durations. -/
def runs (W : Schedule α) : Timeline :=
  if h : ∃ r, W.Performs r then
    ⟨W.length, fun i => (W.take i).time, h.choose_spec.pos,
      h.choose_spec.ni, h.choose_spec.steps⟩
  else choice timeline_nonempty_run

namespace Performs
variable (h : W.Performs r)
include h

lemma runs_n : W.runs.n = W.length := by simp [runs, show ∃ r, W.Performs r from ⟨_, h⟩]

lemma runs_t (i) : W.runs.t i = (W.take i).time := by
  simp [runs, show ∃ r, W.Performs r from ⟨_, h⟩]

lemma runs_start : W.runs.start = 0 := by
  rw [Timeline.start, h.runs_t, take_zero, time_nil]

lemma runs_stop : W.runs.stop = W.time := by
  rw [Timeline.stop, h.runs_t, h.runs_n, take_length]

lemma runs_span : W.runs.span = Set.Icc 0 W.time := by
  rw [Timeline.span, h.runs_start, h.runs_stop]

lemma runs_dur {i} (hi : i < W.length) : W.runs.dur i = (W.get i).dur.col := by
  rw [Timeline.dur, h.runs_t, h.runs_t, h.time_step hi, add_sub_cancel_left]

lemma runs_fits : W.runs.Fits r where
  pos := h.min
  le i hi := by
    rw [h.runs_n] at hi; rw [h.runs_dur hi]
    exact h.lower (get_mem hi)

lemma le : r ≤ 1 := (h.lower (get_mem h.pos)).trans
  (h.upper (get_mem h.pos)).norm_col

section
omit [Inhabited α]

lemma time_append' {r' : ℝ} (u : U.Performs r') :
    (W ++ U).time = W.time + U.time :=
  time_append h.slow u.slow

lemma append (u : U.Performs r) : (W ++ U).Performs r :=
  ⟨h.keeps.append u.keeps, by rw [length_append]; exact h.small.add u.small,
    u.chimes.right, h.min⟩

lemma mono {r' : ℝ} (p : 0 < r') (l : r' ≤ r) : W.Performs r' :=
  ⟨fun _ hx => ⟨(h.keeps _ hx).pos, h.upper hx, l.trans (h.lower hx)⟩, h.small, h.chimes, p⟩

end

lemma runs_left_t (u : U.Performs r) {i} (hi : i ≤ W.length) :
    (W ++ U).runs.t i = W.runs.t i := by
  rw [(h.append u).runs_t, h.runs_t]
  congr 1
  transfer j [hi]
  exact List.take_append_of_le_length hi

lemma runs_right_t (u : U.Performs r) (i) :
    (W ++ U).runs.t (W.length + i) = W.time + U.runs.t i := by
  rw [(h.append u).runs_t, u.runs_t, ← time_append h.slow (u.slow_take _)]
  congr 1
  transfer j; simp [List.take_append]

end Performs

@[simp] lemma time_prependAll (W : Schedule Spot) (l) : (W.prependAll l).time = W.time := by
  unfold time
  congr 1
  transfer i; simp [Word.prepend, Word.recolor, Function.comp_def, Evt.recolor]

omit [Scale] in
@[simp] lemma length_prependAll (W : Schedule Spot) (l) :
    (W.prependAll l).length = W.length := by
  transfer i; simp [Word.prepend, Word.recolor]

omit [Scale] in
lemma get_prependAll {U : Schedule Spot} (l) {i} (hi : i < U.length) :
    ((U.prependAll l).get i).dur = (U.get i).dur ∧
      ((U.prependAll l).get i).atom = (U.get i).atom.prepend l := by
  transfer j [hi]
  simp [Word.prepend, Word.recolor, List.getElem?_eq_getElem hi, Evt.recolor]

namespace Performs

variable {W : Schedule Spot}

lemma prependAll (h : W.Performs r) (l) : (W.prependAll l).Performs r := by
  let f := ⌜fun x : Evt Spot => x.recolor (·.prepend ↧l)⌝
  have eq x : (f x).dur = x.dur := by transfer i; rfl
  rw [show W.prependAll l = W.imap f by transfer i; rfl]
  obtain ⟨a, ha, e⟩ := h.chimes
  refine ⟨?_, by rw [length_imap]; exact h.small,
    ⟨_, mem_imap.mpr ⟨_, ha, rfl⟩, by rw [eq]; exact e⟩, h.min⟩
  simp_rw [KeepsTime, mem_imap]
  rintro _ ⟨x, hx, rfl⟩
  rw [eq]; exact h.keeps x hx

lemma runs_prependAll (h : W.Performs r) (l) : (W.prependAll l).runs = W.runs := by
  have : ∀ A B : Timeline, A.n = B.n → A.t = B.t → A = B := by
    rintro ⟨⟩ ⟨⟩ e f
    cases e; cases f; rfl
  apply this
  · rw [(h.prependAll _).runs_n, h.runs_n, length_prependAll]
  funext i
  rw [(h.prependAll _).runs_t, h.runs_t, ← time_prependAll (W.take i) l]
  congr 1
  transfer j; simp [Word.prepend, Word.recolor]

end Performs
end Hyperfinite.Hyper

end

end OAI.Analysis.AsymptoticField
