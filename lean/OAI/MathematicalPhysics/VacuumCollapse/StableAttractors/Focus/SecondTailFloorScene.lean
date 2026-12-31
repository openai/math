module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailMeasureScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailPlacid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ScrollEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# The regular lane of the plot ([V] K)

Work with **whole books**, even for extracting Taylor coefficients.
No need to adjust truncations to the tick of interest (contrast the
statement layer `Trench` with its local hypotheses and truncations).
In families under consideration, books are finite with controlled
support depth (sub-power in the scale gauge); we only read coefficients
at ordinary orders.

* `plot` evaluates the actual slow field and slots.
* `low` uses regular parts, recording the note coefficients exactly; includes
  a global spacetime extension, useful also in the classical arguments.
* `high` denotes the *trimmed* regular metric/slots plot.
  (`low` and `high` specialize to `Scroll.floor` and `Scroll.flat`.)

For a fixed past interval and either gauge (ordinary or sub-power),
we use `Score` for the estimates; its classical counterpart `Scorecard`
gives classical estimates through all lids.
We give the basic plot facts and estimates here, before treating the trim.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped EvRW
open ER Veil Tail Set Filter Topology
open scoped Accelerate

variable {c : Source.Config} {j : Job c} {G : Gauge} {I : Set ℝ}
local notation "𝔓" => ℝ × ℝ

namespace Logbook

/-- Canonical extension from below, coefficient by coefficient. -/
def basement (b : Logbook c) (j : Job c) : Book TenF :=
  fun n => regPart j.D (b.metric n)

/-- Regular plot, before trim. Unlike `Logbook.under`, use the whole book. -/
def low (b : Logbook c) (j : Job c) (e : 𝔓) : Chord c :=
  ((b.basement j).eval e, (b.plot e).2)

/-- Regular plot trimmed **after** polynomial evaluation. -/
def high (b : Logbook c) (j : Job c) (e : 𝔓) : Chord c :=
  (b.low j e).trim j

end Logbook

/-- Classical estimates: tame entries through every finite lid. No Taylor relations. -/
structure Scorecard (j : Job c) (b : Logbook c) : Prop where
  ground : Ground j
  ok : b.OK
  chord : b.chord 0 = j.chord
  resounds (t) : (b.chord t).Resounds j

/-- Estimates on a book family. Also used to test a single scorecard. -/
structure Score (j : Job c) (G : Gauge) (I : Set ℝ) (b : ℋ (Logbook c)) : Prop where
  lid : Lid I
  card : Ev (Scorecard j b)
  tame (t : ℋ Tick) : Chord.Tame j G I (b.chord t)
  depth (t : ℋ Tick) (_ : Ev (b.chord t ≠ 0)) : G.Dom (t.n : ℋ ℝ) 1

/-! ### Books of chords -/

theorem Ground.under_zero (h : Ground j) : (0 : Chord c).under j = 0 :=
  Prod.ext (regPart_zero h.sturdy) rfl

namespace Scorecard
variable {b : Logbook c} (h : Scorecard j b)
include h

theorem chord_ok : Book.OK b.chord := by
  unfold Logbook.chord
  constructor
  · rw [Function.support_prodMk, Function.support_prodMk]
    exact h.ok.metric.1.union (h.ok.slots.1.union h.ok.profile.1)
  · exact fun t ht => Prod.ext (h.ok.metric.2 t ht)
      (Prod.ext (h.ok.slots.2 t ht) (h.ok.profile.2 t ht))

theorem basement : (b.basement j).OK :=
  h.ok.metric.map _ (regPart_zero h.ground.sturdy)

theorem under_ok : Book.OK (fun t => (b.chord t).under j) :=
  h.chord_ok.map (fun q => q.under j) h.ground.under_zero

theorem low (e) : b.low j e = Book.eval e (fun t => (b.chord t).under j) :=
  Prod.ext (Book.eval_map h.under_ok (LinearMap.fst ..) e) (Prod.ext
    (Book.eval_map h.under_ok ((LinearMap.fst ..).comp (LinearMap.snd ..)) e)
    (Book.eval_map h.under_ok ((LinearMap.snd ..).comp (LinearMap.snd ..)) e))

theorem start : b.plot 0 = j.chord := by
  rw [Logbook.plot, Book.eval_origin, Book.eval_origin, Book.eval_origin]
  exact h.chord

theorem origin : b.low j 0 = j.chord.under j := by
  rw [h.low, Book.eval_origin, h.chord]

theorem flip (a y) : b.low j (-a, y) = b.low j (a, y) := by
  rw [h.low, h.low]
  exact Book.eval_flip h.under_ok (a, y)

theorem below (e) :
    EqOn (b.plot e).metric (b.low j e).metric (j.D.core ∩ j.D.punct) := by
  intro y hy
  change b.metric.eval e y = (b.basement j).eval e y
  rw [Book.eval_apply h.ok.metric, Book.eval_apply h.basement]
  exact congrArg (Book.eval e) (funext fun t => (h.ground.core_agrees (b.chord t) hy).symm)

/-! ### Regularity -/

theorem reg (e y) :
    CAt ⊤ (fun z => (b.low j z.1).metric z.2) (e, y) :=
  Book.eval_c_joint h.basement contDiffAt_fst fun t =>
    ((h.resounds t).reg h.ground y).comp _ contDiffAt_snd

theorem slots (e y) :
    CAt ⊤ (fun z => (b.low j z.1).slots z.2) (e, y) :=
  Book.eval_c_joint h.ok.slots contDiffAt_fst fun t =>
    ((h.resounds t).slots y).comp _ contDiffAt_snd

theorem covered (e) : tsupport (b.low j e).profile ⊆ j.box := by
  refine closure_minimal (fun y hy => by_contra fun he => hy ?_) h.ground.tight.compact.isClosed
  have hs (t) : tsupport (b.profile t) ⊆ j.box :=
    Ev.const_iff.mp ((h.resounds t) 0).support
  have hz (t) : b.profile t y = 0 :=
    by_contra fun hn => he (hs t (subset_closure hn))
  change b.profile.eval e y = 0
  rw [Book.eval_apply h.ok.profile]
  simp [Book.eval, hz]

/-! ### The full regular plot still records all note coefficients -/

variable [c.Ready]

theorem readable (z) : b.Readable j z :=
  h.ground.readable h.chord (fun _ _ => h.resounds _)

theorem records (z) : Records j z b.chord (b.low j) := by
  obtain ⟨s, hs⟩ := h.under_ok.support
  have hz (t) (ht : t ∉ s ∪ Finset.Iic z) := hs t fun hm => ht (Finset.mem_union_left _ hm)
  rw [funext fun e => (h.low e).trans (Book.eval_sum _ hz e)]
  exact .polynomial h.ground.acoustic (h.readable z).ready
    (fun _ ht => Finset.mem_union_right _ (Finset.mem_Iic.mpr ht))
    (fun t _ => (h.resounds t).clear h.ground)

theorem base_pitch (t) :
    (b.low j 0).pitch t = j.chord.pitch t :=
  ((h.records 0).pitch t).base.trans (by rw [h.chord, h.ground.key_eq])

theorem tc_error (z t) :
    plotCoeff z (fun e => (b.low j e).error j t) = b.error j z t :=
  ((h.records z).error t).unique ((h.readable z).error t)

end Scorecard

/-! ### Estimates -/

namespace Score

variable {b : ℋ (Logbook c)} (h : Score j G I b)
include h

theorem ground : Ground j := Ev.const_iff.mp (h.card.mono fun h => h.ground)

theorem past : Ev (Tail.Past I) := lid_past h.lid

variable {e : ℋ (𝔓)} (he : Ev (‖e‖ ≤ 1))
include he

/-- Evaluate a selection of fields from the chord coefficients. Transfer
any uniform symbol bound to the plot, paying unit parameter costs. -/
theorem eval {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι] [Fintype ι]
    {x : ℋ E} {cost : ℋ (ι → ℝ)} {size : ℋ ℝ}
    (f : Chord c → E → F) (hf : f 0 = 0)
    (bound : ∀ t : ℋ Tick, G.Sym ⊤ (f (b.chord t)) x cost size) :
    G.Sym ⊤ (fun z => Book.eval z.1 (fun t => f (b.chord t)) z.2)
      (e, x) (Sum.elim 1 cost) size :=
  Book.eval_est (h.card.mono fun h => h.chord_ok.map _ hf)
    (fun t ht => h.depth t (ht.mono fun hn eq => hn ((congrArg f eq).trans hf)))
    bound he

theorem slots (t : ℋ ℝ) (ht : Ev (t ∈ I)) :
    G.Sym ⊤ (fun z => (b.low j z.1).slots z.2) (e, t) 1 1 := by
  rw [← Sum.elim_one_one]
  exact h.eval he Chord.slots rfl fun _ => (h.tame _).slots t ht

theorem profile (y : ℋ (X 3)) :
    G.Sym ⊤ (fun z => (b.low j z.1).profile z.2) (e, y) 1 1 := by
  rw [← Sum.elim_one_one]
  exact h.eval he Chord.profile rfl fun _ => (h.tame _).profile y

theorem reg (x : ℋ Pt) (hx : Ev (x 0 ∈ I)) :
    G.Sym ⊤ (fun z => (b.low j z.1).metric z.2) (e, x) 1 1 := by
  rw [← Sum.elim_one_one]
  exact h.eval he (fun q => (q.under j).metric) (regPart_zero h.ground.sturdy)
    fun t => (h.tame t).sym_under h.ground h.lid x hx

end Score

/-! ### Sources of scores -/

theorem Scorecard.score {b : Logbook c} (h : Scorecard j b) (l) :
    Score j ordinary (Iio l) b where
  lid := .inr ⟨l, rfl⟩
  card := Ev.all h
  tame t := by
    by_cases hq : Ev (b.chord t = 0)
    · evrw [hq]
      exact Chord.Tame.disk.zero
    obtain ⟨z, _, e⟩ := World.in_finite h.chord_ok.1 (x := t) (Ev.not_iff.mpr hq)
    evrw [e]
    exact h.resounds z l
  depth t ht := by
    obtain ⟨z, _, e⟩ := World.in_finite h.chord_ok.1 (x := t) ht
    evrw [e]
    exact Gauge.Dom.const _

variable {v : j.Venue} {K : Scale}

private theorem Score.of_scroll (hg : Ground j) {s : ℋ (Scroll c)}
    (hs : Ev (Scroll.Neat v s))
    (hc : ∀ t : ℋ Tick, Both K (Chord.Tame j) (s.chord t))
    (hd : ∀ t : ℋ Tick, Ev (s.Touched t) → K.Bd 0 (fun [Cur] => (t.n : ℝ))) :
    Score j K.g univ s.toLogbook where
  lid := .inl rfl
  card := by
    have hr : Ev (∀ t, (s.chord t).Resounds j) :=
      Ev.forall_iff.mpr fun t => (hc t).classic
    evt [hr, hs]
    exact ⟨hg, hs.ok.toOK, hs.base, hr⟩
  tame t := (hc t).now
  depth t ht := Scale.Bd.zero_iff.mp (hd t (ht.mono Or.inl))

theorem Scroll.Packed.score {s : ℋ (Scroll c)} (hs : Packed v K s)
    (hg : Ground j) : Score j K.g univ s.toLogbook :=
  .of_scroll hg hs.neat hs.chord hs.depth

variable {pin : Bool} {r : ℝ} {w : ℋ (World j)}

theorem World.Healthy.score (hw : Healthy v K pin r w) (hg : Ground j) :
    Score j K.g univ w.scroll.toLogbook :=
  .of_scroll hg hw.neat (fun t => (hw.safe t).chord.tame) hw.scrollDepth

/-! ### Time rhythm -/

/-- Time periodicity, except in the pinned case at variation ticks
(where instead require vanishing in the past). -/
def Tempo (j : Job c) (pin : Bool) (b : Logbook c) : Prop :=
  ∀ t, Chord.Beat j (pin && t.δ) (b.chord t)

theorem Scroll.Rhythm.tempo {s : Scroll c} (h : Rhythm v pin s) :
    Tempo j pin s.toLogbook :=
  h.chord

theorem World.Healthy.tempo (hw : Healthy v K pin r w) :
    Ev (Tempo j pin w.scroll.toLogbook) :=
  hw.rhythm.mono fun h => h.tempo

theorem Chord.Beat.under (hg : Ground j) {q : Chord c} (h : Beat j pin q) :
    Beat j pin (q.under j) := by
  cases pin
  · change q.Periodic j at h
    exact ⟨regPart_periodic hg.sturdy hg.deck.nest.echo (fun y _ => h.metric y), h.slots⟩
  change q.Late at h
  refine ⟨fun y hy => ?_, h.slots, h.profile⟩
  change regPart j.D q.metric y = 0
  rw [regPart_past hg.sturdy y q.metric 0 (fun x _ hx => h.metric x (hx.trans hy)),
    regPart_zero hg.sturdy]
  rfl

namespace Tempo
variable {b : Logbook c} {e : 𝔓}

private theorem sum (h : Tempo j pin b) (hg : Ground j) (s : Finset Tick)
    (w : Tick → ℝ) (r : Bool) (hw : ∀ t, (pin && t.δ) ≠ r → w t = 0) :
    Chord.Beat j r (∑ t ∈ s, w t • (b.chord t).under j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    cases r
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht]
    by_cases he : (pin && t.δ) = r
    · rw [add_comm]
      exact ih.step (he ▸ (h t).under hg) _
    rw [hw t he, zero_smul, zero_add]
    exact ih

/-- Periodicity (pinned case: on the horizontal). -/
theorem periodic (h : Tempo j pin b) (hs : Scorecard j b)
    (he : pin = false ∨ e.2 = 0) :
    (b.low j e).Periodic j := by
  obtain ⟨s, hz⟩ := hs.under_ok.support
  rw [hs.low, Book.eval_sum _ hz]
  refine h.sum hs.ground s _ false (fun t ht => ?_)
  simp only [Bool.not_eq_false, Bool.and_eq_true] at ht
  have hy := he.resolve_left (by simp [ht.1])
  simp [Tick.mono, ht.2, hy]

/-- In pinned case, the offset vertically from horizontal vanishes in the past. -/
theorem past (h : Tempo j true b) (hs : Scorecard j b) (e : 𝔓) :
    Chord.Late (b.low j e - b.low j (e.1, 0)) := by
  obtain ⟨s, hz⟩ := hs.under_ok.support
  simp only [hs.low, Book.eval_sum _ hz, ← Finset.sum_sub_distrib, ← sub_smul]
  refine h.sum hs.ground s _ true (fun t ht => ?_)
  simp only [Bool.true_and, Bool.not_eq_true] at ht
  simp [Tick.mono, ht]

end Tempo

/-! ### Specializations (for evaluation) -/

theorem Scorecard.low_silent {b : Logbook c} (h : Scorecard j b)
    (hb : ∀ t, t ≠ 0 → b.chord t = 0) (e) :
    b.low j e = j.chord.under j := by
  have hz : ∀ t ∉ ({0} : Finset Tick), (b.chord t).under j = 0 := by
    intro t ht
    rw [hb t (by simpa using ht), h.ground.under_zero]
  rw [h.low, Book.eval_sum _ hz]
  simp [h.chord]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
