module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Desk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block

/-!
# Framework for the compact iteration

ADS exterior, especially `par`.
In broad outline we have

* a stationary preparation and an outer solution;
* a main iteration, in particular for the glider used in the shell;
* private iterations in disks.

This file concerns the common **single step**, its mathematical hypotheses,
and how to combine many parts of its proof.

The iteration is infinite even in the real statement; a countable saturation
giving just an unlimited number of stages would not suffice. We use checkpoints
given by explicit real predicates; the invariant is thus internal. For a step
with given *menu* (fixed finite exponents), we can work in an ultralimit,
doing e.g. all-orders analysis. A transfer then works with menu-dependent
thresholds. See the scheduling results for how we run all the steps, with
synchronization.

* `Stage.Script` gives the checkpoint and other tests.
* `Stage.Scenario` is the setting of the single step proof.
* `Stage.Play` is the schedule for running the actual iterations.
* See `Cast`, `Hand`, `Written` for single-step quantified choices,
  `Solver` for the single-step conclusion, and `Log` for a run.
* See also the contribution commands for supplying data and proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Ultra ZoomCalc

/-! ## Product state

A bus carries data from many sources. To allow independent definitions and
proofs we use a dynamic product, a large type with lenses (projections) to
arbitrary small types, rather than a specific big structure. In actual use we
only pack finitely many components and give specific names and data structures
to the payloads.

These products are used for

* environment data, persistent through the iteration;
* state data at the checkpoint;
* tokens for some choices.

No consistency across types is required here; all projection laws needed for
the designated payloads will be proved.
-/

structure Bus.Packet where
  read (α : Type) [Nonempty α] : α

structure Bus where
  port : ℕ → Bus.Packet

namespace Bus

instance : Inhabited Packet := ⟨⟨fun _ h => Classical.choice h⟩⟩

instance : Inhabited Bus := ⟨⟨fun _ => default⟩⟩

open Classical in
def Packet.of {α : Type} (a : α) : Packet :=
  ⟨fun β h => if e : α = β then cast e a else Classical.choice h⟩

theorem Packet.read_of {α : Type} [Nonempty α] (a : α) :
    (Packet.of a).read α = a := dite_eq_left rfl

@[expose] def get {α : Type} [Nonempty α] (n : ℕ) (b : Bus) : α :=
  (b.port n).read α

theorem get_eq {α : Type} [Nonempty α] {n : ℕ} {b : Bus} {a : α}
    (h : b.port n = Packet.of a) : b.get n = a := by
  rw [get, h, Packet.read_of]

end Bus

namespace Stage
open Desk

/-! ## Sites and clock -/

/-- Disk index for a private lane. -/
abbrev DiskID := Fin 4

inductive Lane
  | main
  | disk (i : DiskID)
  deriving DecidableEq

instance : Finite Lane := by
  refine Finite.of_surjective (fun o : Option DiskID => o.elim Lane.main Lane.disk) ?_
  rintro (_ | i)
  · exact ⟨none, rfl⟩
  · exact ⟨some i, rfl⟩

/-- Including a world index lets even raw tests (real, pointwise) conveniently
read global data depending on it. In a late-step proof the indices may be
arbitrary, so we won't have the usual block estimates at those indices *unless*
included explicitly in test hypotheses. -/
structure Site where
  lane : Lane
  world : UIdx
  env : Bus

section
variable [Request] [Design] [Forecast]

structure Input extends Site where
  mark : Mark

@[expose] def Input.shift (p : Input) (j : ℤ) : Input :=
  { p with mark := p.mark.shift j }

@[expose] def Input.next (p : Input) : Input := p.shift 1

end

namespace Lane

variable [Request] [Design] [Block]

/-- A starting log-frequency weight at the block zoom. Thus on main,
the first new frequency will be `m` to the power `-1/(s 235)`. -/
@[expose] def startWt : Lane → ℝ
  | main => s 800 / (s 235 : ℝ) / s 240
  | disk _ => s 570

theorem startWt_pos (l : Lane) : 0 < l.startWt := by
  cases l
  · exact div_pos (div_pos (Nat.cast_pos.mpr (s_pos (by decide)))
      (Nat.cast_pos.mpr (s_pos (by decide)))) (Nat.cast_pos.mpr (s_pos (by decide)))
  · exact Nat.cast_pos.mpr (s_pos (by decide))

@[expose] def start (l : Lane) : Hy ℝ := d ^ (-l.startWt)

theorem start_eq (l : Lane) [UIdx] : l.start = stepR (-l.startWt) :=
  (stepR_eq _).symm

theorem one_lt_start (l : Lane) [UIdx] : 1 < l.start := by
  rw [← Real.rpow_zero d]
  exact Real.rpow_lt_rpow_of_exponent_gt d_pos d_lt_one
    (neg_lt_zero.mpr l.startWt_pos)

end Lane

variable [Request] [Design] [Forecast] [Block]

/-- Initial parameters of the clock, also for late steps. -/
structure Input.InitialData (p : Input) : Prop where
  start : p.mark.book.start = @Lane.start _ _ _ p.lane p.world
  first : p.mark.book.sched.page 0 = firstMenu

/-! ## Actual schedule and standard stages -/

class Play [Request] [Design] [Forecast] [Block] where
  sched : Hy Schedule
  first [UIdx] : sched.page 0 = firstMenu
  rich (n : ℕ) : Ev (n ≤ sched.ready 0)
  /-- A standard cutoff, so late-step promises work on the entire
  tail, leaving just finitely many standard stages. -/
  cutoff : ℕ

namespace Play

variable [Play]

@[expose] def album (l : Lane) : Hy Album where
  sched := sched
  speed := Menu.ratio
  one_lt_speed := Menu.one_lt_ratio
  start := l.start
  one_lt_start := l.one_lt_start

@[expose] def mark (l : Lane) (i : ℤ) : Hy Mark := ⟨album l, i⟩

@[expose] def input (l : Lane) [u : UIdx] (env : Bus) (i : ℤ) : Input :=
  ⟨⟨l, u, env⟩, mark l i⟩

theorem initialData (l : Lane) [UIdx] (env : Bus) (i : ℤ) :
    (input l env i).InitialData :=
  ⟨rfl, first⟩

theorem X_zero (l : Lane) [UIdx] : (mark l 0).X = l.start :=
  (album l).X_zero

/-- At standard stages the desk hypotheses hold. -/
@[expose, instance_reducible] def desk (l : Lane) (i : ℤ) : Desk := by
  have x : Ev ((mark l 0).X = stepR (-l.startWt)) :=
    .of_forall ((X_zero l).trans (Lane.start_eq l))
  let base : Desk := Desk.of (mark l 0) rich (.of_forall (show _ = Menu.ratio from rfl))
    (.of_forall (show _ = firstMenu from first)) (Lane.startWt_pos l) x
  let z := @Desk.shift _ _ _ _ base i
  have eqn : @Desk.here _ _ _ _ z = @mark _ _ _ _ _ l i := by
    change @mark _ _ _ _ _ l (0+i) = @mark _ _ _ _ _ l i
    rw [zero_add]
  exact { z with
    here := mark l i
    rich := by rw [← eqn]; exact @Desk.rich _ _ _ _ z
    speed_eq := by rw [← eqn]; exact @Desk.speed_eq _ _ _ _ z
    page_shift := by rw [← eqn]; exact @Desk.page_shift _ _ _ _ z
    X_shift := by rw [← eqn]; exact @Desk.X_shift _ _ _ _ z }

instance isCompact (l : Lane) (i : ℤ) :
    @Compact _ _ _ _ (desk l i) := @Compact.mk _ _ _ _ (desk l i) rfl

theorem desk_not_late (l : Lane) (i : ℤ) :
    ¬ @Late _ _ _ _ (desk l i) := by
  intro h
  have : i+1 ≤ i := ev_const.mp (h (i+1))
  omega

instance isInitial (l : Lane) (i : ℤ) :
    @Initial _ _ _ _ (desk l i) _ :=
  @Desk.initial _ _ _ _ (desk l i) _ (desk_not_late l i)
    (.of_forall first)

end Play

/-! ## Scheduling requests

We collect finitely many such requests before choosing `Play`; see `Agenda`.
-/

/-- A raw requirement on late steps of the schedule, possibly
universally quantified over other data. To request this, prove it at
desks (fixed menu) at unlimited indices; we can then arrange it on an
entire tail.

This is used in particular for the step solver. Requirements such as
on the book start or the environment should be included in the predicate
as hypotheses, so `stable` can take an arbitrary late compact desk. -/
structure Promise where
  p : Lane → Mark → Prop
  stable (l : Lane) [Zoom] [Desk] [Compact] : Late → Ev (p l here)

@[expose] def Promise.Honored (r : Promise) [Play] : Prop :=
  Ev (∀ l (i : ℤ), Play.cutoff ≤ i → r.p l (Play.mark l i))

/-- A different kind of scheduling request: specify arbitrary lower bounds
on frequencies, depending on menu and readiness. To be feasible it suffices
that these bounds work at startup for every standard readiness. This way,
for example, we can get high derivative estimates from checks on all
derivatives up to the readiness. -/
structure Reserve where
  bound : Hy (Lane → Menu → ℕ → ℝ)
  startup (l : Lane) (n : ℕ) : Ev (bound l firstMenu n ≤ l.start)

@[expose] def Reserve.Honored (r : Reserve) [Play] : Prop :=
  Ev (∀ l (i : ℤ), 0 ≤ i →
    ∀ n ≤ (Play.mark l i).ready, r.bound l (Play.mark l i).page n ≤ (Play.mark l i).X)

/-- Combine tail with finite head. -/
theorem Play.all_steps {P : Hy (ℤ → Prop)} [Play]
    (tail : Ev (∀ i : ℤ, Play.cutoff ≤ i → P i))
    (head : ∀ i : ℤ, 0 ≤ i → Ev (P i)) :
    Ev (∀ i : ℤ, 0 ≤ i → P i) := by
  have aux (n : ℕ) : Ev (∀ i : ℤ, 0 ≤ i → i < n → P i) := by
    induction n with
    | zero => exact .of_forall (by intro i hi hi'; omega)
    | succ n ih =>
      filter_upwards [ih, head n (Nat.cast_nonneg _)] with u a b i hi hi'
      by_cases he : i = n
      · subst i; exact b
      exact a i hi (by omega)
  filter_upwards [tail, aux Play.cutoff] with u t h i hi
  exact (lt_or_ge i (Play.cutoff : ℤ)).elim (h i hi) (t i)

class Agenda where
  promises : List Promise
  reserves : List Reserve

class Grants [Agenda] [Play] : Prop where
  promise (r : Promise) : r ∈ Agenda.promises → r.Honored
  reserve (r : Reserve) : r ∈ Agenda.reserves → r.Honored

/-! ## Single-step predicates -/

abbrev EnvTest := Input → Prop
abbrev ValidTest := Input → Bus → Prop
abbrev CheckTest := Input → Bus → Bus → Prop
abbrev NoteTest := Input → Bus → Bus → Bus → Bus → Prop
abbrev ExtraTest := [Zoom] → [Desk] → [Compact] → Lane → Hy Bus → Prop

/-- All tests of the step procedure. The first four are raw (real,
pointwise) tests and the last is an external hypothesis.

* At each step we can assume `ok` at current input (for example,
  this can check a high-derivative reserve according to readiness).
* `valid` means a token is admissible.
* `check p t s` is the checkpoint at tokens `t` (carrying some choices,
  as specified below) and state `s`.
* `note p t s t' s'` is a guarantee through this step, for example
  tracking increments.
* For standard stages we can assume the extra hypotheses (especially
  at stage zero). This lets us, for example, use special estimates at
  the block zoom, and compatibility with specific earlier constructions.

See `Works` for exact quantifiers and `Scenario` for the case split.
-/
class Script [Request] [Design] [Forecast] [Block] where
  ok : EnvTest
  valid : ValidTest
  check : CheckTest
  note : NoteTest
  extra : ExtraTest

section
variable [Script]

/-- Step success. A token here can be fixed *before*
learning

* the input state, assumed to pass the checkpoint with that token
  (or arbitrary, in case of stage zero),
* and the token of the next stage, which is just required to be admissible.

This leaves only a dependent choice problem to get the infinite run:
choose all tokens first, then step through the states. -/
@[expose] def Works (p : Input) : Prop :=
  ∃ t, Script.valid p t ∧
    ∀ s t', (p.mark.i ≠ 0 → Script.check p t s) →
      Script.valid p.next t' →
      ∃ s', Script.check p.next t' s' ∧ Script.note p t s t' s'

/-- Setting in the ultrapower for proving the step.

In the early case (nonnegative, standard index) we can assume
the zoom is *exactly* the block zoom, worlds are actual, and we have
the `extra` hypotheses. In the late case (`Late`) none of these
are needed. In either case we have the specific initial data of the clock
(at the given worlds) and we can assume the real environment tests.
-/
class Scenario [z : Zoom] [Desk] [Compact] where
  lane : Lane
  world : Hy UIdx
  env : Hy Bus
  stage : Ev (0 ≤ here.i)
  clock : Ev (Input.InitialData ⟨⟨lane, world, env⟩, here⟩)
  good : Ev (Script.ok ⟨⟨lane, world, env⟩, here⟩)
  zoom (h : ¬ Late) : z = Block.zoom
  actual (h : ¬ Late) [u : UIdx] : world = u
  extra (h : ¬ Late) : Script.extra lane env

namespace Scenario
variable [z : Zoom] [Desk] [Compact] [Scenario]

/-- Current real input, in a scenario. -/
@[expose] def point : Hy Input := ⟨⟨lane, world, env⟩, here⟩

theorem point_clock : Ev point.InitialData := clock
theorem point_good : Ev (Script.ok point) := good

theorem early (h : ¬ Late) : ∃ n : ℕ, Ev (here.i = n) :=
  Desk.early stage h

theorem initial (h : ¬ Late) : Initial :=
  Desk.initial h (clock.mono (fun h => h.first))

end Scenario

/-! ## Single step: witnesses and proof obligations -/

open Scenario

/-- Chosen token at this step. -/
class Cast where
  token [Zoom] [Desk] [Compact] [Scenario] : Hy Bus

/-- After our token is fixed, we are also given:
an input state, and the incoming token for the *next* state. -/
class Hand [Cast] [Zoom] [Desk] [Compact] [Scenario] where
  old : Hy Bus
  incoming : Hy Bus
  current : Ev (Script.valid point Cast.token)
  checkpoint : Ev (here.i ≠ 0 → Script.check point Cast.token old)
  legal : Ev (Script.valid point.next incoming)

/-- Our output state. -/
class Written [Cast] where
  new [Zoom] [Desk] [Compact] [Scenario] [Hand] : Hy Bus

open Hand

/-- Obligation for a validity test. -/
abbrev ValidGoal [Cast] (test : ValidTest) : Prop :=
  ∀ [Zoom] [Desk] [Compact] [Scenario],
    Ev (test point Cast.token)

/-- Obligation for a checkpoint test. -/
abbrev CheckGoal [Cast] [Written] (test : CheckTest) : Prop :=
  ∀ [Zoom] [Desk] [Compact] [Scenario] [Hand],
    Ev (test point.next incoming Written.new)

/-- Obligation for a guarantee ("note"). -/
abbrev NoteGoal [Cast] [Written] (test : NoteTest) : Prop :=
  ∀ [Zoom] [Desk] [Compact] [Scenario] [Hand],
    Ev (test point Cast.token old incoming Written.new)

class ValidDone [Cast] : Prop where
  done : ValidGoal Script.valid

class CheckDone [Cast] [Written] : Prop where
  done : CheckGoal Script.check

class NoteDone [Cast] [Written] : Prop where
  done : NoteGoal Script.note

/-- Result assembled from those proofs. -/
class Solver : Prop where
  works [Zoom] [Desk] [Compact] [Scenario] : Ev (Works point)

theorem solve [Cast] [Written] [ValidDone] [CheckDone] [NoteDone] : Solver where
  works := by
    intro _ _ _ _
    unfold Works
    refine ev_exists.mpr ⟨Cast.token, ev_and.mpr ⟨ValidDone.done, ?_⟩⟩
    refine ev_forall.mpr (fun s => ev_forall.mpr (fun t =>
      ev_imp.mpr (fun c => ev_imp.mpr (fun v => ?_))))
    let : Hand := ⟨s, t, ValidDone.done, c, v⟩
    exact ev_exists.mpr ⟨Written.new, ev_and.mpr ⟨CheckDone.done, NoteDone.done⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Stage.solve

/-! ## Solver and scheduling -/

/-- To run it later, seek this promise. -/
@[expose] def Solver.promise [Solver] : Promise where
  p l z := ∀ w e, let p : Input := ⟨⟨l, w, e⟩, z⟩
    p.InitialData → Script.ok p → Works p
  stable := by
    intro l _ _ _ hl
    apply ev_forall.mpr
    intro w
    apply ev_forall.mpr
    intro e
    apply ev_imp.mpr
    intro c
    apply ev_imp.mpr
    intro g
    let : Scenario :=
      ⟨l, w, e, hl 0, c, g, (· hl |>.elim), (· hl |>.elim), (· hl |>.elim)⟩
    exact Solver.works

/-- The solver-specific scheduling grant. -/
class Solver.Scheduled [Solver] [Play] : Prop where
  honored : Solver.promise.Honored

end

/-! ## Actual environments -/

class MainEnv [Play] where
  env : Hy Bus

class DiskEnv [Play] where
  env (id : DiskID) : Hy Bus

namespace Play

variable [Play]

@[expose] def main [MainEnv] (i : ℤ) : Hy Input :=
  input .main MainEnv.env i

@[expose] def disk [DiskEnv] (id : DiskID) (i : ℤ) : Hy Input :=
  input (.disk id) (DiskEnv.env id) i

/-- Environment test at every step. -/
abbrev AllOK (test : EnvTest) (l : Lane) (env : Hy Bus) : Prop :=
  Ev (∀ i : ℤ, 0 ≤ i → test (input l env i))

/-- Extra test at every standard step. -/
abbrev AllExtra (test : ExtraTest) (l : Lane) (env : Hy Bus) : Prop :=
  ∀ i : ℤ, 0 ≤ i →
    letI := desk l i
    test l env

end Play

section
variable [Play]

abbrev MainOKGoal [MainEnv] (test : EnvTest) : Prop :=
  Play.AllOK test .main MainEnv.env

abbrev DiskOKGoal [DiskEnv] (test : EnvTest) : Prop :=
  ∀ id, Play.AllOK test (.disk id) (DiskEnv.env id)

abbrev MainExtraGoal [MainEnv] (test : ExtraTest) : Prop :=
  Play.AllExtra test .main MainEnv.env

abbrev DiskExtraGoal [DiskEnv] (test : ExtraTest) : Prop :=
  ∀ id, Play.AllExtra test (.disk id) (DiskEnv.env id)

end

section
variable [Script] [Play]

class MainOK [MainEnv] : Prop where
  done : MainOKGoal Script.ok

class DiskOK [DiskEnv] : Prop where
  done : DiskOKGoal Script.ok

class MainExtra [MainEnv] : Prop where
  done : MainExtraGoal Script.extra

class DiskExtra [DiskEnv] : Prop where
  done : DiskExtraGoal Script.extra

end

/-! ## Runs -/

/-- Data of a run; the negative-index entries can be arbitrary.
At zero even the state can be arbitrary. -/
structure Log where
  tok : ℤ → Bus
  state : ℤ → Bus

section
variable [Script]

/-- Quality of an entry and transition. -/
structure Log.Entry (L : Log) (p : Input) : Prop where
  valid : Script.valid p (L.tok p.mark.i)
  check : p.mark.i ≠ 0 → Script.check p (L.tok p.mark.i) (L.state p.mark.i)
  note : Script.note p (L.tok p.mark.i) (L.state p.mark.i)
    (L.tok (p.mark.i+1)) (L.state (p.mark.i+1))

variable [Play]

/-- Run property. -/
@[expose] def Log.Sound (L : Hy Log) (l : Lane) (env : Hy Bus) : Prop :=
  Ev (∀ i : ℤ, 0 ≤ i → L.Entry (Play.input l env i))

/-- The main run. -/
class MainLog [MainEnv] where
  data : Hy Log
  sound : Log.Sound data .main MainEnv.env

/-- The private runs. -/
class DiskLog [DiskEnv] where
  data (id : DiskID) : Hy Log
  sound (id : DiskID) : Log.Sound (data id) (.disk id) (DiskEnv.env id)

/-! ### Producing runs -/

namespace Play
open Scenario

theorem works [Solver] [Solver.Scheduled] (l : Lane) (env : Hy Bus)
    (ok : AllOK Script.ok l env) (extra : AllExtra Script.extra l env) :
    Ev (∀ i : ℤ, 0 ≤ i → Works (input l env i)) := by
  apply all_steps
  · filter_upwards [Solver.Scheduled.honored, ok] with u h good i hi
    exact h l i hi u env (initialData ..) (good i ((Int.natCast_nonneg _).trans hi))
  · intro i hi
    let := desk l i
    let : Scenario := {
      lane := l
      world := fun [u : UIdx] => u
      env := env
      stage := .of_forall hi
      clock := .of_forall (initialData l env i)
      good := ok.mono (fun h => h i hi)
      zoom := fun _ => rfl
      actual := fun _ => rfl
      extra := fun _ => extra i hi
    }
    exact Solver.works

end Play
end

end Stage

/-- Dependent choice with tokens. At the step choose a token so that,
given even a next token and the input state, we can produce the output state. -/
theorem token_recursion {T S : Type*}
    (V : ℤ → T → Prop) (C : ℤ → T → S → Prop) (R : ℤ → T → S → T → S → Prop)
    (init : ∀ t, V 0 t → ∃ s, C 0 t s)
    (step : ∀ i : ℤ, 0 ≤ i → ∃ t, V i t ∧
      ∀ s u, C i t s → V (i+1) u → ∃ s', C (i+1) u s' ∧ R i t s u s') :
    ∃ (t : ℤ → T) (s : ℤ → S), ∀ i : ℤ, 0 ≤ i →
      V i (t i) ∧ C i (t i) (s i) ∧ R i (t i) (s i) (t (i+1)) (s (i+1)) := by
  have : Nonempty T := ⟨(step 0 le_rfl).choose⟩
  choose! t valid advance using step
  obtain ⟨s₀, hs₀⟩ := init (t 0) (valid 0 le_rfl)
  have : Nonempty S := ⟨s₀⟩
  have aux (i : ℤ) (s : S) (hi : 0 ≤ i) (hs : C i (t i) s) :
      ∃ s', C (i+1) (t (i+1)) s' ∧ R i (t i) s (t (i+1)) s' :=
    advance i hi _ _ hs (valid _ (by omega))
  choose! f hf hf' using aux
  let s (i : ℤ) : S :=
    Int.inductionOn' (motive := fun _ => S) i 0 s₀ (fun i _ => f i) (fun _ _ a => a)
  have sz : s 0 = s₀ := Int.inductionOn'_self
  have sn (i : ℤ) (hi : 0 ≤ i) : s (i+1) = f i (s i) :=
    Int.inductionOn'_add_one hi
  refine ⟨t, s, fun i hi => ?_⟩
  have hs : C i (t i) (s i) := by
    induction i, hi using Int.leInduction with
    | base => rwa [sz]
    | succ i hi ih =>
      rw [sn i hi]
      exact hf _ _ hi ih
  refine ⟨valid i hi, hs, ?_⟩
  rw [sn i hi]
  exact hf' _ _ hi hs

namespace Stage

variable [Request] [Design] [Forecast] [Block] [Script] [Solver] [Play] [Solver.Scheduled]

theorem Play.run (l : Lane) (env : Hy Bus)
    (ok : Play.AllOK Script.ok l env) (extra : Play.AllExtra Script.extra l env) :
    ∃ L : Hy Log, Log.Sound L l env := by
  unfold Log.Sound
  apply (ev_exists (P := fun (L : Log) => ∀ i : ℤ, 0 ≤ i → L.Entry (Play.input l env i))).mp
  filter_upwards [Play.works l env ok extra] with a w
  let p := Play.input l env
  obtain ⟨t, s, h⟩ := token_recursion
    (fun i => Script.valid (p i))
    (fun i t s => i ≠ 0 → Script.check (p i) t s)
    (fun i => Script.note (p i))
    (fun _ _ => ⟨default, fun e => (e rfl).elim⟩)
    (by
      intro i hi
      obtain ⟨t, v, a⟩ := w i hi
      refine ⟨t, v, fun s u hs hu => ?_⟩
      obtain ⟨s', hs', note⟩ := a s u hs hu
      exact ⟨s', fun _ => hs', note⟩)
  refine ⟨⟨t, s⟩, fun i hi => ?_⟩
  obtain ⟨v, c, r⟩ := h i hi
  exact ⟨v, c, r⟩

@[instance_reducible]
def runMain [MainEnv] [MainOK] [MainExtra] : MainLog :=
  let h := Play.run .main MainEnv.env MainOK.done MainExtra.done
  ⟨h.choose, h.choose_spec⟩

@[instance_reducible]
def runDisk [DiskEnv] [DiskOK] [DiskExtra] : DiskLog :=
  let h i := Play.run (.disk i) (DiskEnv.env i) (DiskOK.done i) (DiskExtra.done i)
  ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Stage.runMain SmoothBranching.ADS.Ext.Stage.runDisk

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
