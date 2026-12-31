module

public import Mathlib.Tactic.IrreducibleDef
public import OAI.MathematicalPhysics.NewtonianGravity.Test
public import OAI.MathematicalPhysics.NewtonianGravity.One.TrainDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Knobs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Dim
public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateBasic
public import OAI.MathematicalPhysics.NewtonianGravity.One.OuterDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Quantifier order in the scheduled construction

Paper I §§J.1, ZD.1 and M.3. This file sets up

* a common (fixed) `Problem` for all stages to work on;
* taking all installations etc. on a hierarchy of design parameters (`Three.Knobs`);
* the runs of a test: one for each central index, program operand, ghost and
  centered joint value in a generous envelope;
* filters to work uniformly, varying these. "Eventually" at the level
  of runs means: for sufficiently well-chosen design parameters, for a
  sufficiently long initial prefix of blocks with prescribed choices, for every
  test with sufficiently good computational bounds respecting that prefix, for
  sufficiently large central index,
  for every sufficiently short program operand, for all permitted levels and ghosts.
  A query means one focus encounter in a run; estimates are uniform in its index;
* the query-scale widths; flux balance and surplus;
* `Here`: computation/prediction in the same context.

The main filter definitions are irreducible to avoid performance issues
during elaboration or kernel checking with heavily nested filters;
use the API/their defining equations instead of definitional equality.

These filters directly support the `Tame` style of estimates. E.g., at every run
the installation stays fixed, but it needn't take the same numerical bounds
across designs; it suffices to have uniformity of *exponents* to obtain
moderateness w.r.t. suitable scales.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

/-- For modular existence proofs. Use this to name choices at a specification
interface; one can prove existence and hence that the choice works later.
Not exposed even though many definitions in the construction are exposed.
-/
def select {α : Sort*} [Nonempty α] (P : α → Prop) : α := Classical.epsilon P

theorem select_spec {α : Sort*} [Nonempty α] {P : α → Prop} (h : ∃ x, P x) :
    P (select P) :=
  Classical.epsilon_spec h

@[expose] section

open Set Filter
open OAI.MathematicalPhysics.NewtonianGravity.Three (Dim Knobs hierarchy)

/-! ## Fixed parameters -/

/-- Spin + frame dimension. -/
def spinDim (d : ℕ) : ℕ := 2 * d - 2

def shapeDim (p d : ℕ) : ℕ := 2 * d * p - 2 * bivDim d - 2

/-- How many powers of shape width the surplus should afford, to
pay for all shape dimensions, two powers in the counting factor, and
100 powers per spin and frame dimension (both ends) and per extra
variable (two). This will allow choosing spin width ≤ shape width ^ 100.
See the width balance calculation below. -/
def widthCharge (D : Dim) : ℕ :=
  shapeDim D.p D.d + 2 + 100 * (2 * spinDim D.d + 2)

private theorem hundred_le_charge (D : Dim) : (100 : ℝ) ≤ widthCharge D := by
  have : 100 ≤ widthCharge D := by unfold widthCharge; omega
  exact_mod_cast this

/-- Have a power `δ` to spare, with the exponent `W` for shrinking
departures sufficiently small in comparison. -/
structure Margin (D : Dim) {r : ℕ} (p : Palette r) (W δ : ℝ) : Prop where
  pos : 0 < W
  small : widthCharge D * W ≤ δ
  δpos : 0 < δ
  δsmall : δ ≤ 1 / 10
  lower : ∀ a, δ ≤ p.θ a
  surplus : ∀ a, δ ≤ surplus D.N D.d (p.θ a)

/-- Taking $W$ small. -/
theorem Palette.Good.margin {r} {p : Palette r} (D : Dim) (hp : p.Good D.N D.d) :
    ∃ W : ℚ, ∃ δ : ℝ, Margin D p W δ := by
  let lo (a) := min (p.θ a : ℝ) (surplus D.N D.d (p.θ a))
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ lo Finset.univ_nonempty
  let δ := min (lo i) (1 / 10)
  have hpδ : 0 < δ := lt_min (lt_min (hp i).1 (hp i).2.2) (by norm_num)
  have low (a) : δ ≤ lo a := (min_le_left ..).trans (hi a (Finset.mem_univ a))
  have h : (0 : ℝ) < widthCharge D :=
    lt_of_lt_of_le (by norm_num) (hundred_le_charge D)
  obtain ⟨W, hpW, hW⟩ := exists_rat_btwn (div_pos hpδ h)
  exact ⟨W, δ, hpW, (le_div_iff₀' h).mp hW.le, hpδ, min_le_right ..,
    fun a => (low a).trans (min_le_left ..), fun a => (low a).trans (min_le_right ..)⟩

/-- Fixed data before working on the hierarchy. The period is fixed too; this
is useful for local estimates with a bounded horizon. In contrast, the step
in bits `l` can depend on design parameters. -/
structure Problem where
  D : Dim
  hp : 2 ≤ D.p
  m : Mass D.Body
  m_pos : m.Pos
  m_total : m.total = 1
  t : Train D.Body D.Ext
  ordered : t.Ordered m
  r : ℕ
  pal : Palette r
  good : pal.Good D.N D.d
  Wq : ℚ
  δ : ℝ
  margin : Margin D pal Wq δ
  period : ℕ
  period_pos : 0 < period
  l : Knobs → ℕ
  l_pos : ∀ k, 0 < l k

namespace Problem

variable (P : Problem)

abbrev W : ℝ := P.Wq

theorem budget : 100 * P.W ≤ P.δ :=
  (mul_le_mul_of_nonneg_right (hundred_le_charge _) P.margin.pos.le).trans P.margin.small

def theme (k : Knobs) : Theme P.r := ⟨P.pal, P.l k, P.period⟩

theorem via {α β : Type*} {f : α → β} {l : Filter α} {m : Filter β}
    (h : ∀ F : β → Prop, (∀ᶠ b in m, F b) → ∀ᶠ a in l, F (f a)) : Tendsto f l m :=
  fun s => h (· ∈ s)

/-! ## Outer parameters -/

/-- Fixed data at a design and test. Programs may depend on this, as may
thresholds for the center. -/
structure Outer where
  k : Knobs
  test : Test P.r

/-- The filter expressing: for good designs, then sufficiently long prefixes,
for all valid tests. -/
irreducible_def outer : Filter P.Outer :=
  hierarchy.bind fun k =>
    atTop.bind fun j : ℕ =>
      (principal {t : Test P.r | t.Robust P.m j ∧ t.Prefix P.pal j}).map
        fun t => ⟨k, t⟩

theorem eventually_outer {F : P.Outer → Prop} :
    (∀ᶠ o in P.outer, F o) ↔
      ∀ᶠ k in hierarchy, ∀ᶠ j in (atTop : Filter ℕ),
        ∀ t : Test P.r, t.Robust P.m j ∧ t.Prefix P.pal j → F ⟨k, t⟩ := by
  rw [outer_def]; rfl

theorem outer_k : Tendsto Outer.k P.outer hierarchy := by
  refine via fun _ h => ?_
  rw [eventually_outer]
  exact h.mono fun _ hk => Eventually.of_forall fun _ _ _ => hk

theorem outer_diag : ∃ f : P.Outer → ℕ, Tendsto f P.outer atTop :=
  ⟨_, (Three.tendsto_knob_ord 0).comp P.outer_k⟩

theorem outer_robust (J : Knobs → ℕ) :
    ∀ᶠ o in P.outer, o.test.Robust P.m (J o.k) := by
  rw [eventually_outer]
  exact Eventually.of_forall fun k => (eventually_ge_atTop (J k)).mono fun _ hj _ h => h.1.mono hj

theorem outer_prefix (J : Knobs → ℕ) :
    ∀ᶠ o in P.outer, o.test.Prefix P.pal (J o.k) := by
  rw [eventually_outer]
  exact Eventually.of_forall fun k => (eventually_ge_atTop (J k)).mono fun _ hj _ h => h.2.mono hj

/-! ## Runs -/

/-- One central index, joint, program choice. -/
structure Run where
  o : P.Outer
  c : ℕ
  prog : ℕ
  E : ℝ
  J : Biv P.D.d
  ghost : Ghost

namespace Run

variable {P} (x : P.Run)

abbrev k := x.o.k
abbrev test := x.o.test

/-- Scalar conserved operand; same as `OAI.MathematicalPhysics.NewtonianGravity.centeredInput`. -/
def z : ℝ := x.E * ‖x.J‖ ^ 2 + 2

/-- The one schedule for this run. -/
def song : Song P.r :=
  ⟨P.theme x.k, x.c, x.test.sched x.z x.c x.ghost, x.ghost.label x.c⟩

/-- Future-stop quotas. -/
def q : ℕ → ℝ := x.test.stop x.z x.c

/-- Past stops. -/
def p : ℕ → Bool := x.test.past x.z x.c

structure Valid : Prop where
  good : x.z ∈ x.test.good
  prog : x.prog ≤ x.c
  level : ‖(x.E, x.J)‖ ≤ x.song.L 0 ^ P.δ
  quota : Quota x.q

def withGhost (τ : Ghost) : P.Run := { x with ghost := τ }

theorem msg_eq (j) :
    x.song.msg j = x.ghost.label x.c j := by
  refine List.take_of_length_le ?_
  change (x.ghost.take (ghostDepth x.c j)).length ≤ _
  rw [Ghost.length_take]
  exact ghostDepth_le ..

end Run

irreducible_def Outer.fiber {P : Problem} (o : P.Outer) : Filter P.Run :=
  atTop.bind fun c : ℕ =>
    principal {x : P.Run | x.o = o ∧ x.c = c ∧ x.Valid}

theorem Outer.eventually_fiber {P : Problem} (o : P.Outer) {F : P.Run → Prop} :
    (∀ᶠ x in o.fiber, F x) ↔
      ∀ᶠ c in (atTop : Filter ℕ),
        ∀ x, x.o = o ∧ x.c = c ∧ x.Valid → F x := by
  rw [Outer.fiber_def]; rfl

/-- All runs with valid joint data and sufficiently short program. -/
irreducible_def run : Filter P.Run := P.outer.bind Outer.fiber

theorem eventually_run {F : P.Run → Prop} :
    (∀ᶠ x in P.run, F x) ↔
      ∀ᶠ o in P.outer, ∀ᶠ x in o.fiber, F x := by
  rw [run_def]; rfl

namespace Outer

variable {P} (o : P.Outer)

theorem fiber_o : ∀ᶠ x in o.fiber, x.o = o := by
  rw [eventually_fiber]; exact Eventually.of_forall fun _ _ h => h.1

theorem fiber_k : ∀ᶠ x in o.fiber, x.k = o.k :=
  o.fiber_o.mono fun _ h => congrArg _ h

theorem fiber_valid : ∀ᶠ x in o.fiber, x.Valid := by
  rw [eventually_fiber]; exact Eventually.of_forall fun _ _ h => h.2.2

theorem fiber_c : Tendsto Run.c o.fiber atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  rw [eventually_fiber]
  exact (eventually_ge_atTop b).mono fun _ hc x hx => hc.trans_eq hx.2.1.symm

end Outer

theorem eventually_fiber_run {F : P.Outer → P.Run → Prop} :
    (∀ᶠ o in P.outer, ∀ᶠ x in o.fiber, F o x) ↔
    ∀ᶠ x in P.run, F x.o x := by
  rw [eventually_run]
  exact eventually_congr <| Eventually.of_forall fun o =>
    eventually_congr <| o.fiber_o.mono fun _ e => by rw [e]

theorem run_o : Tendsto Run.o P.run P.outer := by
  refine via fun G h => ?_
  rw [eventually_run]
  exact h.mono fun o ho => o.fiber_o.mono fun _ hx => hx.symm ▸ ho

theorem run_k : Tendsto Run.k P.run hierarchy := P.outer_k.comp P.run_o

theorem run_valid : ∀ᶠ x in P.run, x.Valid :=
  P.eventually_run.mpr (Eventually.of_forall Outer.fiber_valid)

theorem run_c : Tendsto Run.c P.run atTop :=
  via fun _ h => P.eventually_run.mpr (Eventually.of_forall fun o => o.fiber_c.eventually h)

theorem run_prefix (J : Knobs → ℕ) : ∀ᶠ x in P.run, x.song.Prefix (J x.k) := by
  rw [eventually_run]
  filter_upwards [P.outer_prefix J] with o pre
  rw [Outer.eventually_fiber]
  exact Filter.Eventually.mono pre fun _ hp x ⟨rfl, rfl, v⟩ => hp _ v.good _

/-! ## Queries -/

/-- A run and a focus encounter. -/
structure Query where
  x : P.Run
  i : ℤ

/-- Estimates uniform in encounters. -/
irreducible_def queries : Filter P.Query :=
  P.run.bind fun x => (⊤ : Filter ℤ).map fun i => ⟨x, i⟩

theorem eventually_queries {F : P.Query → Prop} :
    (∀ᶠ q in P.queries, F q) ↔
      ∀ᶠ x in P.run, ∀ i, F ⟨x, i⟩ := by
  simp [queries_def]

namespace Query

variable {P} (q : P.Query)

abbrev o := q.x.o
abbrev k := q.o.k
abbrev song := q.x.song

abbrev h := q.song.h q.i
abbrev n := q.song.n q.i
abbrev L := q.song.L q.i
abbrev V := q.song.V q.i

def a : ℝ := q.L ^ q.k.A

def u : ℝ := q.L ^ q.k.η

def next : P.Query := ⟨q.x, q.i + 1⟩
def prev : P.Query := ⟨q.x, q.i - 1⟩

/-- Whether there is a past stop request at this encounter. -/
def past : Bool := decide (q.i ≤ 0) && q.x.p q.i.natAbs

def withGhost (τ : Ghost) : P.Query := ⟨q.x.withGhost τ, q.i⟩

def shift (j : ℤ) : P.Query := ⟨q.x, q.i + j⟩

@[simp] theorem shift_zero : q.shift 0 = q := by simp [shift]
theorem shift_one : q.shift 1 = q.next := rfl
theorem shift_neg_one : q.shift (-1) = q.prev := rfl
theorem shift_shift (i j : ℤ) : (q.shift i).shift j = q.shift (i + j) :=
  congrArg _ (add_assoc ..)

@[simp] theorem prev_next : q.prev.next = q := congrArg _ (sub_add_cancel ..)
@[simp] theorem next_prev : q.next.prev = q := congrArg _ (add_sub_cancel_right ..)

@[simp] theorem shift_x (j) : (q.shift j).x = q.x := rfl
@[simp] theorem shift_i (j) : (q.shift j).i = q.i + j := rfl
@[simp] theorem next_x : q.next.x = q.x := rfl
@[simp] theorem next_i : q.next.i = q.i + 1 := rfl
@[simp] theorem prev_x : q.prev.x = q.x := rfl
@[simp] theorem prev_i : q.prev.i = q.i - 1 := rfl

theorem c_le_h : q.x.c ≤ q.h := q.song.c_le_h q.i
theorem i_le_h : q.i.natAbs ≤ q.h := q.song.natAbs_le_h q.i
theorem h_le_n : q.h ≤ q.n := q.song.h_le_n q.i (P.l_pos _)

theorem one_le_L : 1 ≤ q.L := q.song.one_le_L _
theorem L_pos : 0 < q.L := q.song.L_pos _
theorem V_pos : 0 < q.V := q.song.V_pos _
theorem one_le_a : 1 ≤ q.a := Real.one_le_rpow q.one_le_L (q.k.lo_pos _).le
theorem one_le_u : 1 ≤ q.u := Real.one_le_rpow q.one_le_L (q.k.lo_pos _).le
theorem a_pos : 0 < q.a := zero_lt_one.trans_le q.one_le_a
theorem u_pos : 0 < q.u := zero_lt_one.trans_le q.one_le_u

theorem n_shift (j : ℤ) : ((q.n : ℤ) - (q.shift j).n).natAbs ≤ P.l q.k * j.natAbs :=
  q.song.n_shift q.i j

end Query

theorem query_x : Tendsto Query.x P.queries P.run :=
  via fun _ h => P.eventually_queries.mpr (h.mono fun _ hx _ => hx)

theorem query_o : Tendsto Query.o P.queries P.outer := P.run_o.comp P.query_x
theorem query_k : Tendsto Query.k P.queries hierarchy := P.run_k.comp P.query_x

theorem query_valid : ∀ᶠ q in P.queries, q.x.Valid := P.query_x.eventually P.run_valid
theorem query_prefix (J : Knobs → ℕ) :
    ∀ᶠ q in P.queries, q.song.Prefix (J q.k) :=
  P.query_x.eventually (P.run_prefix J)

theorem query_iff {α : Type*} {l : Filter α} {q : α → P.Query} :
    Tendsto q l P.queries ↔ Tendsto (fun i => (q i).x) l P.run :=
  ⟨P.query_x.comp, fun h => via fun _ H =>
    (h.eventually (P.eventually_queries.mp H)).mono fun i hi => hi (q i).i⟩

theorem tendsto_next : Tendsto Query.next P.queries P.queries := P.query_iff.mpr P.query_x
theorem tendsto_prev : Tendsto Query.prev P.queries P.queries := P.query_iff.mpr P.query_x
theorem tendsto_shift (j : ℤ) : Tendsto (fun q => q.shift j) P.queries P.queries :=
  P.query_iff.mpr P.query_x

/-! ## Divergence and transferring estimates per outer parameter -/

theorem at_c {F : P.Outer → ℕ → Prop}
    (h : ∀ᶠ o in P.outer, ∀ᶠ c in atTop, F o c) :
    ∀ᶠ q in P.queries, F q.o q.x.c :=
  P.query_x.eventually <|
    (P.eventually_fiber_run (F := fun o x => F o x.c)).mp
      (h.mono fun o ho => o.fiber_c.eventually ho)

theorem at_h {F : P.Outer → ℕ → Prop}
    (h : ∀ᶠ o in P.outer, ∀ᶠ c in atTop, F o c) :
    ∀ᶠ q in P.queries, F q.o q.h :=
  (P.at_c (F := fun o c => ∀ b ≥ c, F o b)
      (h.mono fun _ ho => eventually_forall_ge_atTop.mpr ho)).mono
    fun q hq => hq q.h q.c_le_h

theorem at_n {F : P.Outer → ℕ → Prop}
    (h : ∀ᶠ o in P.outer, ∀ᶠ c in atTop, F o c) :
    ∀ᶠ q in P.queries, F q.o q.n :=
  (P.at_h (F := fun o c => ∀ b ≥ c, F o b)
      (h.mono fun _ ho => eventually_forall_ge_atTop.mpr ho)).mono
    fun q hq => hq q.n q.h_le_n

theorem at_L {F : P.Outer → ℝ → Prop}
    (h : ∀ᶠ o in P.outer, ∀ᶠ x in atTop, F o x) :
    ∀ᶠ q in P.queries, F q.o q.L :=
  P.at_n (F := fun o n => F o (2 ^ n))
    (h.mono fun _ ho => (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually ho)

theorem tendsto_h : Tendsto Query.h P.queries atTop :=
  tendsto_atTop.mpr fun b => P.at_h (F := fun _ n => b ≤ n)
    (Eventually.of_forall fun _ => eventually_ge_atTop b)

theorem tendsto_n : Tendsto Query.n P.queries atTop :=
  tendsto_atTop_mono Query.h_le_n P.tendsto_h

theorem tendsto_L : Tendsto Query.L P.queries atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp P.tendsto_n

theorem above_c : Above P.queries Query.o (fun q => (q.x.c : ℝ)) :=
  fun C => P.at_c (F := fun o n => C o < (n : ℝ))
    (Eventually.of_forall fun _ => tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _))

theorem above_h : Above P.queries Query.o (fun q => (q.h : ℝ)) :=
  fun C => (P.above_c C).mono fun q h => h.trans_le (Nat.cast_le.mpr q.c_le_h)

theorem above_n : Above P.queries Query.o (fun q => (q.n : ℝ)) :=
  fun C => (P.above_h C).mono fun q h => h.trans_le (Nat.cast_le.mpr q.h_le_n)

theorem above_L : Above P.queries Query.o Query.L :=
  fun C => P.at_L (F := fun o x => C o < x)
    (Eventually.of_forall fun _ => eventually_gt_atTop _)

theorem above_L_rpow {e : P.Outer → ℝ} (he : ∀ᶠ o in P.outer, 0 < e o) :
    Above P.queries Query.o (fun q => q.L ^ e q.o) :=
  fun C => P.at_L (F := fun o x => C o < x ^ e o)
    (he.mono fun _ ho => (tendsto_rpow_atTop ho).eventually (eventually_gt_atTop _))

theorem above_a : Above P.queries Query.o Query.a :=
  P.above_L_rpow (e := fun o => o.k.A) (Eventually.of_forall fun o => o.k.lo_pos _)

theorem above_u : Above P.queries Query.o Query.u :=
  P.above_L_rpow (e := fun o => o.k.η) (Eventually.of_forall fun o => o.k.lo_pos _)

theorem tendsto_a : Tendsto Query.a P.queries atTop :=
  tendsto_atTop.mpr fun b => (P.above_a (fun _ => b)).mono fun _ h => h.le

theorem tendsto_u : Tendsto Query.u P.queries atTop :=
  tendsto_atTop.mpr fun b => (P.above_u (fun _ => b)).mono fun _ h => h.le

/-! ## Widths and surplus

Paper I §§J.1, ZD.1.

* The joint flux normalization unit `factor` is $L^{dp-q}/V^f$,
  including the cost of angular conditioning.
* Shape coordinates have width $w=L^{-W}$.
* Spin and frame coordinates have width $t$, defined by flux balance in
  terms of $L,V$. To make this width small even relative to many powers
  of $w$, use the positive surplus.
-/

/-- Exponent of L in the width-power formula (before incorporating V). -/
def tBase : ℝ :=
  P.D.d - ((↑(P.D.d * P.D.p) - bivDim P.D.d) +
    (1 + (-P.W) * ↑(shapeDim P.D.p P.D.d + 2)))

namespace Query

variable {P} (q : P.Query)

def factor : ℝ :=
  q.L ^ (P.D.d * P.D.p) / q.L ^ (bivDim P.D.d) / q.V ^ (fluxPower P.D.N P.D.d)

theorem factor_pos : 0 < q.factor :=
  div_pos (div_pos (pow_pos q.L_pos _) (pow_pos q.L_pos _)) (pow_pos q.V_pos _)

theorem factor_eq :
    q.factor =
      (q.L ^ (P.D.d * P.D.p) / q.V ^ (P.D.d * (P.D.p + 2) - 1)) *
        (q.V / q.L) ^ (bivDim P.D.d) := by
  have h : bivDim P.D.d ≤ P.D.d * (P.D.p + 2) - 1 := by
    rcases P.D.hd with h|h <;> rw [h] <;> unfold bivDim <;> omega
  rw [factor, fluxPower, show P.D.N - 1 = P.D.p + 2 by rw [P.D.size]; rfl,
    pow_sub₀ _ q.V_pos.ne' h, div_pow]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  rw [mul_mul_mul_comm, mul_comm (_⁻¹) (_ ^ _)]

theorem L_rpow_le_V : q.L ^ P.δ ≤ q.V :=
  q.song.L_rpow_le_V q.i P.margin.lower

theorem one_le_V : 1 ≤ q.V :=
  (Real.one_le_rpow q.one_le_L P.margin.δpos.le).trans q.L_rpow_le_V

theorem V_le : q.V ≤ q.L ^ (1 - P.δ - P.δ) :=
  q.song.V_le_L_rpow q.i fun a =>
    (P.good a).2.1.le.trans (by linarith only [P.margin.δsmall])

theorem V_le_L : q.V ≤ q.L :=
  q.V_le.trans (Real.rpow_le_self_of_one_le q.one_le_L
    ((sub_le_self _ P.margin.δpos.le).trans (sub_le_self _ P.margin.δpos.le)))

/-- Shape width. -/
def w : ℝ := q.L ^ (-P.W)

theorem w_pos : 0 < q.w := Real.rpow_pos_of_pos q.L_pos _

theorem w_le_one : q.w ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos q.one_le_L (neg_nonpos.mpr P.margin.pos.le)

theorem envelope_le_w : q.L ^ (-P.δ) ≤ q.w ^ 100 := by
  rw [w, ← Real.rpow_mul_natCast q.L_pos.le, neg_mul, mul_comm P.W]
  exact Real.rpow_le_rpow_of_exponent_le q.one_le_L (neg_le_neg P.budget)

theorem w_L : q.L⁻¹ ≤ q.w ^ 100 :=
  calc q.L⁻¹ = q.L ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
       _ ≤ q.L ^ (-P.δ) := Real.rpow_le_rpow_of_exponent_le q.one_le_L
          (neg_le_neg (P.margin.δsmall.trans (by norm_num)))
       _ ≤ _ := q.envelope_le_w

/-- Spin and frame width. -/
def t : ℝ :=
  (q.L ^ P.D.d / (q.factor * (q.L * q.w ^ (shapeDim P.D.p P.D.d + 2)))) ^
    ((↑(2 * spinDim P.D.d + 2) : ℝ)⁻¹)

private theorem rhs_pos :
    0 < q.L ^ P.D.d / (q.factor * (q.L * q.w ^ (shapeDim P.D.p P.D.d + 2))) :=
  div_pos (pow_pos q.L_pos _) (mul_pos q.factor_pos (mul_pos q.L_pos (pow_pos q.w_pos _)))

theorem t_pos : 0 < q.t := Real.rpow_pos_of_pos q.rhs_pos _

/-- Width balance. -/
theorem balance : q.t ^ (2 * spinDim P.D.d + 2) =
    q.L ^ P.D.d / (q.factor * (q.L * q.w ^ (shapeDim P.D.p P.D.d + 2))) :=
  Real.rpow_inv_natCast_pow q.rhs_pos.le (Nat.succ_ne_zero _)

theorem t_pow :
    q.t ^ (2 * spinDim P.D.d + 2) =
    q.L ^ P.tBase * q.V ^ (fluxPower P.D.N P.D.d) := by
  rw [balance, factor, tBase, Real.rpow_sub q.L_pos, Real.rpow_add q.L_pos,
    Real.rpow_add q.L_pos, Real.rpow_sub q.L_pos,
    Real.rpow_mul_natCast q.L_pos.le, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
  rw [div_mul_eq_mul_div, div_div_eq_mul_div, ← div_mul_eq_mul_div]
  rfl

private theorem budget_width (i : Fin (P.r + 1)) :
    P.tBase + (P.pal.θ i : ℝ) * fluxPower P.D.N P.D.d ≤
      (-P.W * 100) * ↑(2 * spinDim P.D.d + 2) := by
  have h := P.margin.small.trans (P.margin.surplus i)
  unfold widthCharge at h
  unfold tBase
  unfold surplus at h
  rw [show (P.D.N : ℝ) = ↑(P.D.p + 3) from congrArg _ P.D.size] at h
  push_cast at h ⊢
  linear_combination h

theorem t_le : q.t ≤ q.w ^ 100 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => (P.pal.θ i : ℝ)) Finset.univ_nonempty
  apply (pow_le_pow_iff_left₀ q.t_pos.le (pow_nonneg q.w_pos.le _)
    (Nat.succ_ne_zero (2 * spinDim P.D.d + 1))).mp
  rw [t_pow]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ q.V_pos.le
      (q.song.V_le_L_rpow q.i fun j => hi j (Finset.mem_univ j)) _)
    (Real.rpow_nonneg q.L_pos.le _)) ?_
  change q.L ^ P.tBase * (q.L ^ (P.pal.θ i : ℝ)) ^ _ ≤ _
  rw [w, ← Real.rpow_mul_natCast q.L_pos.le, ← Real.rpow_add q.L_pos,
    ← Real.rpow_mul_natCast q.L_pos.le (-P.W), ← Real.rpow_mul_natCast q.L_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le q.one_le_L (budget_width i)

theorem t_le_one : q.t ≤ 1 := q.t_le.trans (pow_le_one₀ q.w_pos.le q.w_le_one)

theorem L_rpow_le_t : q.L ^ P.tBase ≤ q.t := by
  have m := le_mul_of_one_le_right (Real.rpow_nonneg q.L_pos.le P.tBase)
    (one_le_pow₀ (n := fluxPower P.D.N P.D.d) q.one_le_V)
  rw [← q.t_pow] at m
  exact m.trans (pow_le_of_le_one q.t_pos.le q.t_le_one (Nat.succ_ne_zero _))

end Query

/-! ## Changing ghosts -/

theorem Run.Valid.withGhost {P : Problem} {x : P.Run} (h : x.Valid) (τ : Ghost) :
    (x.withGhost τ).Valid :=
  ⟨h.good, h.prog, h.level, h.quota⟩

theorem Outer.eventually_all_ghost {P : Problem} (o : P.Outer)
    {F : P.Run → Prop} (h : ∀ᶠ x in o.fiber, F x) :
    ∀ᶠ x in o.fiber, ∀ τ, F (x.withGhost τ) := by
  rw [eventually_fiber] at *
  exact h.mono fun _ hc _ hx τ => hc _ ⟨hx.1, hx.2.1, hx.2.2.withGhost τ⟩

theorem eventually_all_ghost {F : P.Run → Prop} (h : ∀ᶠ x in P.run, F x) :
    ∀ᶠ x in P.run, ∀ τ, F (x.withGhost τ) := by
  rw [eventually_run] at *
  exact h.mono fun o => o.eventually_all_ghost

theorem query_all_ghost {F : P.Query → Prop} (h : ∀ᶠ q in P.queries, F q) :
    ∀ᶠ q in P.queries, ∀ τ, F (q.withGhost τ) := by
  rw [eventually_queries] at *
  exact (P.eventually_all_ghost h).mono fun _ hx i τ => hx τ i

/-! ## The prediction context -/

open NC

variable {P} {α : Type}

/-- The query-world of a prediction context. For each instance this specifies
a focus encounter. It is convenient to allow predicting in a context at a nearby
size index (make calls, e.g., at adjacent encounters). All asymptotic bounds from
the physical construction are available, as they use the same order of choices.
-/
structure Here (S : Late P.Outer α) (q : α → P.Query) : Prop where
  outer : S.outer ≤ P.outer
  rate : S.rate = fun o => o.k.prog
  tendsto_fiber : ∀ᶠ o in S.outer, Tendsto (fun a => (q a).x) (S.fiber o) o.fiber
  depth : ∀ᶠ o in S.outer, ∃ B, ∀ᶠ a in S.fiber o, ((S.n a : ℤ) - (q a).n).natAbs ≤ B

/-- Basic information besides the dither and measured section. -/
structure Preheard (S : Late P.Outer α) (q : α → P.Query) : Prop extends Here S q where
  center : Free S fun a => (q a).x.c
  prog : Free S fun a => (q a).x.prog
  idx : Free S fun a => (q a).i
  mass : Cheap S fun _ => P.m
  z : Cheap S fun a => (q a).x.z

/-- With robust tests, this suffices for recovering long prefixes of the
schedule. -/
structure Heard (S : Late P.Outer α) (q : α → P.Query) : Prop extends Preheard S q where
  listen (B : Three.Knobs → ℕ) :
    Free S fun a => (q a).song.msg (B (q a).k * S.n a)

namespace Here

variable {S : Late P.Outer α} {q q' : α → P.Query}

theorem query (h : Here S q) : Tendsto q S.l P.queries := by
  refine P.query_iff.mpr (via fun _ g => ?_)
  rw [S.eventually_l]
  filter_upwards [h.tendsto_fiber, (P.eventually_run.mp g).filter_mono h.outer] with o hu ho
  exact hu.eventually ho

theorem fiber_o (h : Here S q) :
    ∀ᶠ o in S.outer, ∀ᶠ a in S.fiber o, (q a).o = o :=
  h.tendsto_fiber.mono fun o ho => ho.eventually o.fiber_o

theorem proj (h : Here S q) : ∀ᶠ a in S.l, S.proj a = (q a).o := by
  rw [S.eventually_l]
  filter_upwards [h.fiber_o] with o ho
  filter_upwards [ho, S.proj_ok o] with a hp he
  exact he.trans hp.symm

theorem fiber_k (h : Here S q) :
    ∀ᶠ o in S.outer, ∀ᶠ a in S.fiber o, (q a).k = o.k :=
  h.fiber_o.mono fun _ ho => ho.mono fun _ ha => congrArg _ ha

theorem fiber_n (h : Here S q) :
    ∀ᶠ o in S.outer, Tendsto (fun a => (q a).n) (S.fiber o) atTop := by
  filter_upwards [h.tendsto_fiber] with o ho
  exact tendsto_atTop_mono (fun a => ((q a).c_le_h).trans (q a).h_le_n) (o.fiber_c.comp ho)

theorem size (h : Here S q) :
    ∀ᶠ a in S.l, (q a).n ≤ 2 * S.n a ∧ S.n a ≤ 2 * (q a).n := by
  rw [S.eventually_l]
  filter_upwards [h.depth] with o ho
  obtain ⟨B, hb⟩ := ho
  filter_upwards [hb, (S.big o).eventually (eventually_ge_atTop (2 * B))] with a hab ha
  omega

theorem shift (h : Here S q) (j : ℤ) : Here S (fun a => (q a).shift j) where
  outer := h.outer
  rate := h.rate
  tendsto_fiber := h.tendsto_fiber
  depth := by
    filter_upwards [h.fiber_k, h.depth] with o hk dep
    obtain ⟨B, hb⟩ := dep
    refine ⟨B + P.l o.k * j.natAbs, ?_⟩
    filter_upwards [hk, hb] with a ha hab
    rw [← ha]
    have := (q a).n_shift j
    omega

theorem prev (h : Here S q) : Here S (fun a => (q a).prev) := h.shift (-1)
theorem next (h : Here S q) : Here S (fun a => (q a).next) := h.shift 1

theorem lift {β : Type} {T : Late P.Outer β} {p : β → α}
    (h : Here S q) (he : S.Ext T p) : Here T (fun b => q (p b)) where
  outer := he.outer.trans h.outer
  rate := he.rate.symm.trans h.rate
  tendsto_fiber := by
    filter_upwards [he.fiber, h.tendsto_fiber.filter_mono he.outer] with _ hp ho
    exact ho.comp hp
  depth := by
    filter_upwards [he.fiber, h.depth.filter_mono he.outer] with o hp dep
    obtain ⟨B, hb⟩ := dep
    refine ⟨B, ?_⟩
    filter_upwards [hp.eventually hb] with b hb'
    rw [← he.n]
    exact hb'

theorem congr (h : Here S q) (e : q =ᶠ[S.l] q') : Here S q' where
  outer := h.outer
  rate := h.rate
  tendsto_fiber := by
    filter_upwards [h.tendsto_fiber, S.eventually_l.mp e] with o ho he
    exact ho.congr' (he.mono fun _ => congrArg Query.x)
  depth := by
    filter_upwards [h.depth, S.eventually_l.mp e] with o h e
    obtain ⟨B, h⟩ := h
    refine ⟨B, ?_⟩
    filter_upwards [h, e] with a h e
    exact e ▸ h

end Here

end Problem

end
end OAI.MathematicalPhysics.NewtonianGravity.One
