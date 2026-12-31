module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Bus
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Contributions to the compact iteration

Several parts of the step and scheduling procedures in `Bus` are
formed as finite aggregates.

This file has commands for registering contributions to these aggregates.
For example, `stage_check energy`, with `energy` a checkpoint predicate,
generates two classes:

* `energy.Read`: the overall checkpoint condition implies `energy`.
* `energy.Write`: the step succeeds as regards checking `energy`.

The aggregate (here: forming a conjunction) and associated proofs
(here: supplying `energy.Read` and combining the `Write` proofs to
get the overall step obligation) are constructed downstream, where
all contributions are known. The classes allow us to use ordinary
dependency management for all of this.

Use these commands:

* In public sections
* With identifiers relative to your namespace
* With base section variables `[Request] [Design] [Forecast] [Block]`
* For the bus commands, also have section variables as indicated
* Further assembly contracts can also be section variables, as needed
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage

set_option autoImplicit false

open Ultra ZoomCalc Desk

public section

/-! ## Projection types -/

namespace Link

variable [Request] [Design] [Forecast] [Block]

abbrev OKReads (whole part : EnvTest) :=
  ∀ p, whole p → part p

abbrev ValidReads (whole part : ValidTest) :=
  ∀ p t, whole p t → part p t

abbrev CheckReads (whole part : CheckTest) :=
  ∀ p t s, whole p t s → part p t s

abbrev NoteReads (whole part : NoteTest) :=
  ∀ p t s u r, whole p t s u r → part p t s u r

abbrev ExtraReads (whole part : ExtraTest) :=
  ∀ [Zoom] [Desk] [Compact] l e, whole l e → part l e

abbrev PromiseReads (all : List Promise) (p : Promise) :=
  p ∈ all

abbrev ReserveReads (all : List Reserve) (r : Reserve) :=
  r ∈ all

-- Stores and items here are functions into Bus and Packet respectively,
-- on domains with a number of instance inputs.

abbrev TokenFn [Script] (α : Type*) :=
  [Zoom] → [Desk] → [Compact] → [Scenario] → Hy α

abbrev StateFn [Script] [Cast] (α : Type*) :=
  [Zoom] → [Desk] → [Compact] → [Scenario] → [Hand] → Hy α

abbrev DiskFn (α : Type*) :=
  DiskID → Hy α

abbrev TokenReads [Script] (n : ℕ) (b : TokenFn Bus) (p : TokenFn Bus.Packet) :=
  ∀ [Zoom] [Desk] [Compact] [Scenario] [UIdx], (b : Bus).port n = (p : Bus.Packet)

abbrev StateReads [Script] [Cast] (n : ℕ) (b : StateFn Bus) (p : StateFn Bus.Packet) :=
  ∀ [Zoom] [Desk] [Compact] [Scenario] [Hand] [UIdx], (b : Bus).port n = (p : Bus.Packet)

abbrev MainReads (n : ℕ) (b : Hy Bus) (p : Hy Bus.Packet) :=
  ∀ [UIdx], (b : Bus).port n = (p : Bus.Packet)

abbrev DiskReads (n : ℕ) (b : DiskFn Bus) (p : DiskFn Bus.Packet) :=
  ∀ i [UIdx], (b i).port n = p i

end Link

end
public meta section
open scoped Attributes

/-! ## Contribution commands

The label marks the contribution; in each case, the class constructor's
only field has a type using one of the abbreviations above, with last argument
the item contributed. The class has the instance parameters as needed from
section variables, plus one instance argument (such as `Script`).
-/

scoped register_label_attr stage_read

open Link Lean

private def suffixId (x : Ident) (n : Name) : Ident :=
  mkIdentFrom x (x.getId ++ n)

/-- Checkpoint predicate. Generates `x.Read` (projection `get`) and
`x.Write` (obligation `done`). -/
scoped macro "stage_check " x:ident : command =>
  `(@[stage_read] class $(suffixId x `Read):ident [Script] : Prop where
      get : CheckReads Script.check $x
    class $(suffixId x `Write):ident [Script] [Cast] [Written] : Prop where
      done : CheckGoal $x)

/-- Validity predicate. Generates `x.Read` and `x.Write`. -/
scoped macro "stage_valid " x:ident : command =>
  `(@[stage_read] class $(suffixId x `Read):ident [Script] : Prop where
      get : ValidReads Script.valid $x
    class $(suffixId x `Write):ident [Script] [Cast] : Prop where
      done : ValidGoal $x)

/-- Step guarantee. Generates `x.Read` and `x.Write`. -/
scoped macro "stage_note " x:ident : command =>
  `(@[stage_read] class $(suffixId x `Read):ident [Script] : Prop where
      get : NoteReads Script.note $x
    class $(suffixId x `Write):ident [Script] [Cast] [Written] : Prop where
      done : NoteGoal $x)

/-- Environment condition. Generates `x.Read`, `x.Main` and `x.Disk`. -/
scoped macro "stage_ok " x:ident : command =>
  `(@[stage_read] class $(suffixId x `Read):ident [Script] : Prop where
      get : OKReads Script.ok $x
    class $(suffixId x `Main):ident [Script] [Play] [MainEnv] : Prop where
      done : MainOKGoal $x
    class $(suffixId x `Disk):ident [Script] [Play] [DiskEnv] : Prop where
      done : DiskOKGoal $x)

/-- Early-step hypothesis. Generates `x.Read`, `x.Main` and `x.Disk`. -/
scoped macro "stage_extra " x:ident : command =>
  `(@[stage_read] class $(suffixId x `Read):ident [Script] : Prop where
      get : ExtraReads Script.extra $x
    class $(suffixId x `Main):ident [Script] [Play] [MainEnv] : Prop where
      done : MainExtraGoal $x
    class $(suffixId x `Disk):ident [Script] [Play] [DiskEnv] : Prop where
      done : DiskExtraGoal $x)

/-- Scheduling request. Generates `x.Filed` (proof `mem`). -/
scoped macro "stage_promise " x:ident : command =>
  `(@[stage_read] class $(suffixId x `Filed):ident [Agenda] : Prop where
      mem : PromiseReads Agenda.promises $x)

/-- Scheduling request. Generates `x.Filed`. -/
scoped macro "stage_reserve " x:ident : command =>
  `(@[stage_read] class $(suffixId x `Filed):ident [Agenda] : Prop where
      mem : ReserveReads Agenda.reserves $x)

/-- Token payload at port `n`. Generates `x.Packed` (equation `eqn`).
Needs section variable `[Script]`. -/
scoped macro "stage_token " n:num x:ident : command =>
  `(@[stage_read] class $(suffixId x `Packed):ident [Cast] : Prop where
      eqn : TokenReads $n Cast.token (Bus.Packet.of $x))

/-- State payload at port `n`. Generates `x.Packed`.
Needs section variables `[Script] [Cast]`. -/
scoped macro "stage_state " n:num x:ident : command =>
  `(@[stage_read] class $(suffixId x `Packed):ident [Written] : Prop where
      eqn : StateReads $n Written.new (Bus.Packet.of $x))

/-- Main environment payload at port `n`. Generates `x.Packed`.
Needs section variable `[Play]`. -/
scoped macro "stage_main " n:num x:ident : command =>
  `(@[stage_read] class $(suffixId x `Packed):ident [MainEnv] : Prop where
      eqn : MainReads $n MainEnv.env (Bus.Packet.of $x))

/-- Private lane environment payload at port `n`, parametrized by disk.
Generates `x.Packed`. Needs section variable `[Play]`. -/
scoped macro "stage_disk " n:num x:ident : command =>
  `(@[stage_read] class $(suffixId x `Packed):ident [DiskEnv] : Prop where
      eqn : DiskReads $n DiskEnv.env (fun id => Bus.Packet.of ($x id)))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage
