module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Coord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Arithmetic shop for junction catalogues

The goal of the arithmetic engine is to turn a *seed* into an
actual album of carriers. Starting with
* a physical layout (the waves and preliminary charge data),
* a wiring diagram of locks and probes with the desired charges,
* supply of tuners,
* pole-setting bonds,
* nominal amplitudes and payment scales,

it makes the arithmetic choices, getting actual lattice
frequencies while meeting exact word charges, setting biases
(to high precision), and avoiding undesired vacuum and optical
resonances.

This file defines shared concepts used in that construction.
It also develops the algebra of the hardware.

## Triangular rig for the junction hardware

In the arithmetic step of fitting a hardware layout, we have to
satisfy linear constraints on additive payloads (ultimately:
two toric charges and a return discrepancy) over a hyperfinite
set of carriers. The constraint matrix is sparse: equations use
only standard finite *words*.

The data of a `Rig` isolates the common mechanism which allows
adjustments. Think of a rig divided into *bays*, each with adjustable
legs and one equation (demand). The adjustment is done in two
rounds, early then late; the tuners for each equation are available
to repair that equation without affecting any others through this round.
The normalization also makes one tuner a pivot for the *whole*
system. Thus the linear projection to the constraint kernel is
particularly simple. Its rows are themselves words (`sensor`);
its columns are the pulse responses to single-leg stimuli.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
namespace Ext.J.Fab
open ZoomCalc
open scoped Classical
variable [Zoom]

structure Rig (X : Type) where
  Bay : Tablet
  demand : Bay → Word X
  early : Bay → Bool
  M : ℕ
  tuner : Bay → Fin (M+1) → X

namespace Rig

variable {X R : Type} (r : Rig X)

abbrev pivot (j : r.Bay) : X := r.tuner j 0

structure Valid [Reps X R] [DiscreteZ X] (bound : ℕ) : Prop where
  demand_lifts : Lifts r.demand
  early_lifts : Lifts r.early
  tuner_lifts : Lifts (Function.uncurry r.tuner)
  bound (j x) : (r.demand j x).natAbs ≤ bound
  injective : Function.Injective (Function.uncurry r.tuner)
  own (j k) : r.demand j (r.tuner j k) = 1
  away (i j k) : i ≠ j → (r.early i = true ∨ r.early j = false ∨ k = 0) →
    r.demand i (r.tuner j k) = 0

abbrev Knob := Fin (r.M+1)

variable {A : Type}

/-- Paint on the tuner legs, defaulting to zero. -/
def paint [Zero A] (f : r.Bay → r.Knob → A) : X → A :=
  Function.extend (Function.uncurry r.tuner) (Function.uncurry f) 0

/-- Paint on just the pivot legs. -/
def post [Zero A] (f : r.Bay → A) : X → A :=
  Function.extend r.pivot f 0

def sensor (x : X) : Word X :=
  Word.one x - r.post r.demand x

/-- Transpose kernel projection. -/
def shadow (w : Word X) : Word X :=
  w.dot r.sensor

def pulse (i x : X) : ℤ := r.sensor x i

/-- Finite row span. -/
def Generated (w : Word X) : Prop :=
  ∃ c : Word r.Bay, w = c.dot r.demand

/-- Pivot-column projection of a word. -/
def stencil (w : Word X) : Word r.Bay :=
  w.dot (r.post Word.one)

section
variable [AddCommGroup A]

def readout (f : X → A) (j : r.Bay) : A :=
  (r.demand j).dot f

def project (f : X → A) (x : X) : A :=
  (r.sensor x).dot f

end

/-! ## Basic identities -/

section
variable [Zero A]

theorem paint_out (f : r.Bay → r.Knob → A) {x : X}
    (h : x ∉ Set.range (Function.uncurry r.tuner)) : r.paint f x = 0 :=
  Function.extend_apply' _ _ _ h

theorem post_out (f : r.Bay → A) {x : X} (h : x ∉ Set.range r.pivot) :
    r.post f x = 0 :=
  Function.extend_apply' _ _ _ h

end

@[simp] theorem shadow_zero : r.shadow 0 = 0 := Word.zero_dot _

theorem shadow_add (u v : Word X) :
    r.shadow (u+v) = r.shadow u + r.shadow v := Word.add_dot u v _

theorem shadow_sub (u v : Word X) :
    r.shadow (u-v) = r.shadow u - r.shadow v := Word.sub_dot u v _

theorem shadow_neg (w : Word X) :
    r.shadow (-w) = -r.shadow w := Word.neg_dot w _

theorem shadow_zsmul (n : ℤ) (w : Word X) :
    r.shadow (n • w) = n • r.shadow w :=
  map_zsmul (Word.eval r.sensor) _ _

theorem shadow_one (x : X) :
    r.shadow (Word.one x) = r.sensor x := Word.one_dot _ _

theorem shadow_apply (w : Word X) (i : X) :
    r.shadow w i = w.dot (r.pulse i) := w.dot_apply _ _

theorem sensor_out {x : X} (h : x ∉ Set.range r.pivot) :
    r.sensor x = Word.one x := by rw [sensor, r.post_out _ h, sub_zero]

section
variable [AddCommGroup A]

theorem shadow_dot (w : Word X) (f : X → A) :
    (r.shadow w).dot f = w.dot (r.project f) := w.dot_dot _ _

@[simp] theorem readout_zero : r.readout (0 : X → A) = 0 :=
  funext fun _ => Word.dot_zero _

theorem readout_add (f g : X → A) : r.readout (f+g) = r.readout f + r.readout g :=
  funext fun _ => Word.dot_add _ _ _

theorem readout_sub (f g : X → A) : r.readout (f-g) = r.readout f - r.readout g :=
  funext fun _ => Word.dot_sub _ _ _

end

/-! ## The normalized pivots -/

namespace Valid

variable {r} [Reps X R] [DiscreteZ X] {B : ℕ} (h : r.Valid B)
include h

theorem tuner_inj {i j : r.Bay} {k l : r.Knob} :
    r.tuner i k = r.tuner j l ↔ i = j ∧ k = l :=
  (h.injective.eq_iff (a := (i,k)) (b := (j,l))).trans (Prod.mk.injEq ..).to_iff

theorem pivot_injective : Function.Injective r.pivot :=
  fun _ _ eq => (h.tuner_inj.mp eq).1

theorem paint_tuner [Zero A] (f : r.Bay → r.Knob → A) (j : r.Bay) (k : r.Knob) :
    r.paint f (r.tuner j k) = f j k :=
  h.injective.extend_apply (Function.uncurry f) 0 (j,k)

theorem post_pivot [Zero A] (f : r.Bay → A) (j : r.Bay) :
    r.post f (r.pivot j) = f j :=
  h.pivot_injective.extend_apply ..

theorem demand_pivot [DecidableEq r.Bay] (i j : r.Bay) :
    r.demand i (r.pivot j) = if i = j then 1 else 0 := by
  split
  · subst i; exact h.own ..
  · exact h.away _ _ _ ‹_› (.inr (.inr rfl))

theorem sensor_on (j : r.Bay) :
    r.sensor (r.pivot j) = Word.one (r.pivot j) - r.demand j := by
  rw [sensor, h.post_pivot]

theorem sensor_pivot (x : X) (j : r.Bay) : r.sensor x (r.pivot j) = 0 := by
  by_cases hx : x ∈ Set.range r.pivot
  · obtain ⟨i,rfl⟩ := hx
    rw [h.sensor_on]

    simp only [Finsupp.sub_apply, Word.one_apply, h.demand_pivot, h.pivot_injective.eq_iff,
      sub_self]
  · rw [r.sensor_out hx, Word.one_apply, ite_eq_right]
    exact fun he => hx ⟨j, he.symm⟩

theorem pulse_pivot (j : r.Bay) : r.pulse (r.pivot j) = 0 :=
  funext (fun x => h.sensor_pivot x j)

theorem shadow_pivot (w : Word X) (j : r.Bay) :
    r.shadow w (r.pivot j) = 0 := by
  rw [shadow_apply, h.pulse_pivot, Word.dot_zero]

theorem stencil_apply (w : Word X) (j : r.Bay) : r.stencil w j = w (r.pivot j) := by
  rw [stencil, Word.dot_apply]
  have eq : (fun x => r.post Word.one x j) =
      (fun x => if x = r.pivot j then 1 else 0) := by
    ext x
    by_cases hx : x ∈ Set.range r.pivot
    · obtain ⟨i,rfl⟩ := hx
      simp only [h.post_pivot, Word.one_apply, h.pivot_injective.eq_iff]
    · rw [r.post_out _ hx, ite_eq_right]
      · rfl
      · exact fun he => hx ⟨j, he.symm⟩
  rw [eq, Word.dot_single, zsmul_eq_mul, Int.cast_id, mul_one]

variable [AddCommGroup A]

theorem stencil_dot (w : Word X) (f : r.Bay → A) :
    (r.stencil w).dot f = w.dot (r.post f) := by
  rw [stencil, Word.dot_dot]
  apply Word.dot_congr
  intro x _
  by_cases hx : x ∈ Set.range r.pivot
  · obtain ⟨i,rfl⟩ := hx
    rw [h.post_pivot, h.post_pivot, Word.one_dot]
  · rw [r.post_out _ hx, r.post_out _ hx, Word.zero_dot]

theorem shadow_eq (w : Word X) :
    r.shadow w = w - (r.stencil w).dot r.demand := by
  change w.dot (Word.one - _) = _
  rw [Word.dot_sub, Word.dot_one, h.stencil_dot]

theorem stencil_demand (i : r.Bay) : r.stencil (r.demand i) = Word.one i :=
  Finsupp.ext fun j => by rw [h.stencil_apply, h.demand_pivot, Word.one_apply]

theorem shadow_demand (i : r.Bay) : r.shadow (r.demand i) = 0 := by
  rw [h.shadow_eq, h.stencil_demand, Word.one_dot, sub_self]

theorem shadow_idem (w : Word X) : r.shadow (r.shadow w) = r.shadow w := by
  have : r.stencil (r.shadow w) = 0 :=
    Finsupp.ext fun j => (h.stencil_apply _ j).trans (h.shadow_pivot w j)
  rw [h.shadow_eq, this, Word.zero_dot, sub_zero]

theorem shadow_eq_zero (w : Word X) :
    r.shadow w = 0 ↔ r.Generated w := by
  constructor
  · rw [h.shadow_eq, sub_eq_zero]
    exact fun hw => ⟨_,hw⟩
  · rintro ⟨c,rfl⟩
    rw [shadow, Word.dot_dot,
      show (fun j => (r.demand j).dot r.sensor) = 0 from funext h.shadow_demand,
      Word.dot_zero]

theorem readout_pulse (i : X) : r.readout (r.pulse i) = 0 := by
  funext j
  rw [readout, ← shadow_apply, h.shadow_demand]
  rfl

theorem readout_post (f : r.Bay → A) : r.readout (r.post f) = f := by
  funext j
  rw [readout, ← h.stencil_dot, h.stencil_demand, Word.one_dot]

theorem project_eq (f : X → A) :
    r.project f = f - r.post (r.readout f) := by
  funext x
  rw [Pi.sub_apply, project, sensor, Word.sub_dot, Word.one_dot]
  congr 1
  by_cases hx : x ∈ Set.range r.pivot
  · obtain ⟨i,rfl⟩ := hx
    rw [h.post_pivot, h.post_pivot, readout]
  · rw [r.post_out _ hx, r.post_out _ hx, Word.zero_dot]

theorem readout_project (f : X → A) : r.readout (r.project f) = 0 := by
  rw [h.project_eq, readout_sub, h.readout_post, sub_self]

theorem project_fixed {f : X → A} (hf : r.readout f = 0) : r.project f = f := by
  rw [h.project_eq, hf, sub_eq_self]
  funext x
  by_cases hx : x ∈ Set.range r.pivot
  · obtain ⟨i,rfl⟩ := hx
    exact h.post_pivot 0 i
  · exact r.post_out _ hx

/-! ## Bounds -/

theorem pulse_le (i x : X) : (r.pulse i x).natAbs ≤ 1 + B := by
  have hb : (Word.one x i).natAbs ≤ 1 := by rw [Word.one_apply]; split <;> decide
  by_cases hx : x ∈ Set.range r.pivot
  · obtain ⟨j,rfl⟩ := hx
    rw [pulse, h.sensor_on, Finsupp.sub_apply]
    exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add hb (h.bound ..))
  · rw [pulse, r.sensor_out hx]
    exact hb.trans (Nat.le_add_right ..)

theorem shadow_le (w : Word X) (i : X) :
    (r.shadow w i).natAbs ≤ w.len * (1 + B) := by
  rw [shadow_apply, Word.dot_def, Word.len_eq, Finset.sum_mul]
  refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [zsmul_eq_mul, Int.cast_id, Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (h.pulse_le ..)

/-- Each row is nontrivial if at least two tuners per bay. -/
theorem sensor_ne (hM : 0 < r.M) (x : X) : r.sensor x ≠ 0 := by
  by_cases hx : x ∈ Set.range r.pivot
  · obtain ⟨j,rfl⟩ := hx
    rw [h.sensor_on, sub_ne_zero]
    intro hEq
    have k : 1 < r.M+1 := Nat.add_lt_add_right hM 1
    have eq := h.own j ⟨1,k⟩
    rw [← hEq, Word.one_apply, ite_eq_right] at eq
    · contradiction
    · intro he
      have := congrArg Fin.val (h.tuner_inj.mp he).2
      contradiction
  · rw [r.sensor_out hx]
    intro he
    have l := Word.len_one x
    rw [he, Word.len_zero] at l
    contradiction

/-! ## Two-round settlement -/

theorem tuner_mem (j : r.Bay) (k : r.Knob) :
    r.tuner j k ∈ (r.demand j).support :=
  Finsupp.mem_support_iff.mpr (by rw [h.own]; decide)

theorem readout_tuners (f : X → A) (j : r.Bay)
    (hs : ∀ x ∈ (r.demand j).support, x ∉ Set.range (r.tuner j) → f x = 0) :
    r.readout f j = ∑ k, f (r.tuner j k) := by
  rw [readout, Word.dot_def]
  refine Eq.symm (Finset.sum_of_injOn (r.tuner j) ?_ ?_ ?_ ?_)
  · exact fun _ _ _ _ he => (h.tuner_inj.mp he).2
  · exact fun k _ => h.tuner_mem j k
  · intro x hx hnot
    rw [Finset.coe_univ, Set.image_univ] at hnot
    rw [hs x hx hnot, smul_zero]
  · intro k _
    rw [h.own, one_smul]

/-- In a round (`b = true` early, `false` late), if whenever a row notices
a payment it is on some round tuner, the demand collected is the payment on
its own tuners. In the early round this holds only for early rows. -/
theorem settlement (f : X → A) (j : r.Bay) (b : Bool)
    (hj : r.early j = true ∨ b = false)
    (hs : ∀ x ∈ (r.demand j).support, f x ≠ 0 →
      ∃ i, r.early i = b ∧ x ∈ Set.range (r.tuner i)) :
    r.readout f j = ∑ k, f (r.tuner j k) := by
  refine h.readout_tuners _ _ fun x hx hn => ?_
  by_contra ne
  obtain ⟨i,hi,k,rfl⟩ := hs x hx ne
  have hne : j ≠ i := by
    intro he; subst i
    exact hn ⟨k,rfl⟩
  exact Finsupp.mem_support_iff.mp hx
    (h.away j i k hne (hj.imp_right fun hb => .inl (hi.trans hb)))

theorem settlement_paint (f : r.Bay → r.Knob → A) (j : r.Bay) (b : Bool)
    (hj : r.early j = true ∨ b = false)
    (hs : ∀ i, r.early i ≠ b → ∀ k, f i k = 0) :
    r.readout (r.paint f) j = ∑ k, f j k := by
  rw [h.settlement _ _ b hj]
  · simp only [h.paint_tuner]
  · intro x _ hx
    have : x ∈ Set.range (Function.uncurry r.tuner) := by
      by_contra hn; exact hx (r.paint_out _ hn)
    obtain ⟨⟨i,k⟩,rfl⟩ := this
    refine ⟨i,?_,k,rfl⟩
    by_contra hi
    exact hx ((h.paint_tuner ..).trans (hs i hi k))

end Valid
end Rig

/-! ## Lifting extension along an injection -/

end Ext.J.Fab
end
section
namespace ZoomCalc

variable [Zoom] {A R B S C T D U : Type}
  [Reps A R] [Reps B S] [Reps C T] [Reps D U]

/-- Tabular branch merging: if a function is liftable on a table patch and
on its complement, it is liftable. -/
theorem LiftsOn.table_split [Tabular B] {P : A × B → Prop} {f : A → D} {V : Set A}
    (hp : LiftsOn P (V ×ˢ Set.univ))
    (hok : LiftsOn (fun p : A × B => f p.1) {p | p.1 ∈ V ∧ P p})
    (hfail : LiftsOn f {a | a ∈ V ∧ ¬∃ b, P (a,b)}) : LiftsOn f V := by
  cases isEmpty_or_nonempty B with
  | inl _ =>
    exact hfail.mono fun _ ha => ⟨ha,fun ⟨b,_⟩ => isEmptyElim b⟩
  | inr _ =>
    obtain ⟨g,hg,hg'⟩ := hp.skolem_tab
    refine hp.ex_tab.split ?_ hfail
    exact hok.comp (.pair .id (hg.mono fun _ ha => ha.1))
      fun _ ha => ⟨ha.1,hg' _ ha.1 ha.2⟩

/-- Parametric version: `hx` is where to evaluate, `hh` the default. -/
theorem LiftsOn.extension [Tabular B] [DiscreteZ C] {e : B → C} {g : A → B → D}
    {x : A → C} {h : A → C → D} {V : Set A}
    (he : Lifts e) (hi : Function.Injective e)
    (hg : LiftsOn (fun p : A × B => g p.1 p.2) (V ×ˢ Set.univ))
    (hh : LiftsOn (fun a => h a (x a)) V) (hx : LiftsOn x V) :
    LiftsOn (fun a => Function.extend e (g a) (h a) (x a)) V := by
  refine table_split (P := fun p => e p.2 = x p.1) ?_ ?_ ?_
  · exact (he.comp (.snd .id) (Set.mapsTo_univ ..)).eq
      (hx.comp (.fst .id) fun _ hp => hp.1)
  · refine (hg.mono fun _ hp => ⟨hp.1,Set.mem_univ _⟩).congr fun p hp => ?_
    rw [← hp.2, hi.extend_apply]
  · exact (hh.mono fun _ ha => ha.1).congr fun a ha =>
      (Function.extend_apply' _ _ _ ha.2).symm

theorem lifts_extend [Tabular B] [DiscreteZ C] {e : B → C} {g : B → D}
    {h : C → D} (he : Lifts e) (hi : Function.Injective e)
    (hg : Lifts g) (hh : Lifts h) :
    Lifts (Function.extend e g h) :=
  LiftsOn.extension (g := fun _ => g) (h := fun _ => h) he hi
    (hg.comp (.snd .id) (Set.mapsTo_univ ..)) hh .id

end ZoomCalc
end

/-! ## Liftability -/

section
namespace Ext.J.Fab.Rig.Valid

open ZoomCalc
variable [Zoom] {X R A S : Type} [Reps X R] [DiscreteZ X] [Reps A S]
  {r : Rig X} {B : ℕ} (h : r.Valid B)
include h

theorem pivot_lifts : Lifts r.pivot :=
  h.tuner_lifts.comp (.pair .id (.const (0 : r.Knob))) (Set.mapsTo_univ ..)

theorem paint_lifts [Zero A] {f : r.Bay → r.Knob → A} (hf : Lifts (Function.uncurry f)) :
    Lifts (r.paint f) :=
  lifts_extend h.tuner_lifts h.injective hf (.const 0)

theorem post_lifts [Zero A] {f : r.Bay → A} (hf : Lifts f) :
    Lifts (r.post f) :=
  lifts_extend h.pivot_lifts h.pivot_injective hf (.const 0)

theorem sensor_lifts : Lifts r.sensor :=
  .sub (.word_one .id) (h.post_lifts h.demand_lifts)

theorem shadow_lifts : Lifts r.shadow :=
  .word_dot (f := fun _ => r.sensor) .id (h.sensor_lifts.comp (.snd .id) (Set.mapsTo_univ ..))

theorem pulse_lifts : Lifts (Function.uncurry r.pulse) :=
  (h.sensor_lifts.comp (.snd .id) (Set.mapsTo_univ ..)).word_apply (.fst .id)

variable [AddCommGroup A] [AddCommGroup S] [RepsGroup A S]

theorem readout_lifts {f : X → A} (hf : Lifts f) : Lifts (r.readout f) :=
  h.demand_lifts.word_dot (f := fun _ => f) (hf.comp (.snd .id) (Set.mapsTo_univ ..))

theorem project_lifts {f : X → A} (hf : Lifts f) : Lifts (r.project f) :=
  h.sensor_lifts.word_dot (f := fun _ => f) (hf.comp (.snd .id) (Set.mapsTo_univ ..))

end Ext.J.Fab.Rig.Valid
end

/-! ## Shop

An immutable blueprint. The initial frequency and voice key fields
are ignored. The album `m.album f` is what will actually be used.
-/

namespace Ext.J.Fab
open scoped DPrice

open ZoomCalc

variable [Zoom]

structure Shop extends Album where
  rig : Rig Wave
  target : rig.Bay → Freq
  crew : Team
  first : Wave → Bool
  bucket : Wave → Zed

namespace Shop

variable (m : Shop)

/-- A setting of actual carrier frequencies and voice keys. -/
abbrev Tuning := m.Wave → Freq × K

def album (f : m.Tuning) : Album :=
  { m.toAlbum with
    freq := fun i => (f i).1
    voice := fun i => ((m.voice i).spin, (m.voice i).level, (f i).2) }

/-- During motion we keep track just of the coordinates. -/
abbrev Chart := m.Wave → Coord

def chart [Request] [Design] [Forecast] (s : Stage) (f : m.Tuning) : m.Chart :=
  fun i => (s.frame.lab (f i).1).1

def pipe (x : m.Chart) (i : m.Wave) : Reed :=
  (x i, (m.voice i).spin, (m.voice i).level)

/-- Frequencies realize the rig targets. -/
def Meets (F : m.Wave → Freq) : Prop :=
  m.rig.readout F = m.target

/-- A cluster, using the current chart. -/
def Cluster (x : m.Chart) (a : Ink m.Wave) : Prop :=
  ∀ i ∈ a, ∀ j ∈ a, Price 0 ((x i.2).pitch - (x j.2).pitch)

end Shop

variable [Request] [Design] [Forecast]

section
variable (s : Stage)

/-- Bound for entries of demand rows. -/
abbrev depth : ℕ := s.m.v 230.095

/-- Through this length, generated words are required to be clear. -/
def horizon : ℕ := s.m.v 241.7

/-- Number of pairs needed for bias tuning. -/
def strings (t : Team) : ℕ :=
  if t = .tanner then s.m.v 230.09 else s.m.v 230.04

/-- Precision available on tuning knobs. -/
def dosage (t : Team) : ℕ :=
  if t = .tanner then s.m.v 230.06 else s.m.v 230.01

/-- Chart motion budget. -/
abbrev room := s.ny (s.v 230.457)

end

namespace Shop

variable (m : Shop) (s : Stage)

/-- Intended pole discrepancy. -/
def setpoint (i : m.Wave) : K := mon (s.pole (m.weight i))

/-- Pole discrepancy in a chart, on a bond oriented from the first end. -/
def poleGap (x : m.Chart) (i : m.Wave) : K :=
  s.κ + s.c * ((x i).offset (x (m.bond i)))

/-- Hardware specific to arithmetic. -/
structure Console : Prop where
  rig : m.rig.Valid (depth s)
  first_lifts : Lifts m.first
  second (i) : m.first (m.bond i) = !(m.first i)
  spares : 3 ≤ m.rig.M
  tuner_first (j k) : m.first (m.rig.tuner j k) = true
  /-- The mate of a tuner is private. -/
  idle (p j k) : m.rig.demand p (m.bond (m.rig.tuner j k)) = 0

/-- These conditions suffice when only the hardware matters. -/
structure Usable : Prop extends m.Console s where
  size : Price (-s.volume) (tabCard m.Wave)
  bond_lifts : Lifts m.bond
  inv : Function.Involutive m.bond

/-- The bucket fibers must have price-zero cost. We ask for a stamp,
an auxiliary price-zero-cost label that identifies a wave in its bucket. -/
def Stamped : Prop :=
  ∃ (A : Tablet) (stamp : m.Wave → A), Price 0 (tabCard A) ∧ Lifts stamp ∧
    Function.Injective (fun i => (m.bucket i, stamp i))

structure Wired : Prop extends m.Console s where
  only : m.Only m.crew
  knobs : 2 * strings s m.crew ≤ m.rig.M + 1
  tuner_weight (j k) : m.crew ≠ .tanner → m.weight (m.rig.tuner j k) = .resLo
  target_lifts : Lifts m.target
  mesh (j) : s.OnMesh (m.target j)
  locks (F) : m.Meets F → ∀ h, (m.lock h).dot F = 0
  probes (F) : m.Meets F → ∀ p, (m.probe p).dot F = (s.sound (m.tone p), 0)
  clear (a : Ink m.Wave) : a.card ≤ horizon s → m.rig.Generated a.word → m.Clear a
  bucket_lifts : Lifts m.bucket
  stamped : m.Stamped

theorem Wired.clear_shadow {m : Shop} {s : Stage} (hw : m.Wired s) (a : Ink m.Wave)
    (h : a.card ≤ horizon s) (hz : m.rig.shadow a.word = 0) : m.Clear a :=
  hw.clear _ h ((hw.rig.shadow_eq_zero _).mp hz)

/-! ## Conditions during motion -/

def Spaced (x : m.Chart) : Prop :=
  ∀ j k l, k ≠ l → ExactPrice 0
    ((x (m.rig.tuner j k)).pitch - (x (m.rig.tuner j l)).pitch)

structure Bench (x : m.Chart) : Prop where
  lifts : Lifts x
  pair (i) : Coord.Two (x i) (x (m.bond i)) s.pitchR
  spaced : m.Spaced x

/-- Demand totals. A condition on a chart; after moving to
actual frequencies the totals apply instead to those frequencies. -/
structure Paid (x : m.Chart) : Prop where
  coord (j) : m.rig.readout x j = (s.frame.lab (m.target j)).1
  twist (j) : IntK (m.rig.readout (fun i => s.baseKey (m.pipe x i)) j -
    (s.frame.lab (m.target j)).ell)

/-- Bonds keep their exact discrepancy. -/
def Fixed (x : m.Chart) : Prop :=
  ∀ i, m.first i = true → m.poleGap s x i = m.setpoint s i

/-- Later a high-enough price move needn't maintain exact discrepancies. -/
def Fastened (x : m.Chart) : Prop :=
  ∀ i, m.first i = true →
    Price (s.fy (3 * s.e)) (m.poleGap s x i - m.setpoint s i)

def Nearby (x y : m.Chart) : Prop :=
  ∀ i, Price (room s) (x i - y i)

/-- Conditions maintained as a chart `y` moves from `x`. -/
structure Ledger (x y : m.Chart) : Prop where
  lifts : Lifts y
  near : m.Nearby s y x
  paid : m.Paid s y
  fastened : m.Fastened s y

/-- Conditions on the actual frequencies chosen at `y`. -/
structure Job (y : m.Chart) (f : m.Tuning) : Prop where
  lifts : Lifts f
  near (i) : Price (s.fy 0.06) (m.chart s f i - y i)
  meets : m.Meets (fun i => (f i).1)
  mesh (i) : s.OnMesh (f i).1
  twist (i) : IntK ((f i).2 - (s.frame.lab (f i).1).ell)
  tuned (i) : Price (s.fy 0.20) (s.Λ ((m.album f).note s i))

/-- Accuracy available for targeting biases. -/
def accuracy (i : m.Wave) : ℝ :=
  if m.weight i = .resLo then s.fy (s.v 230.009) else s.fy (s.v 230.059)

def Hits (G : Rest) (f : m.Tuning) (z : m.Wave → K) : Prop :=
  ∀ i, Price (m.accuracy s i) ((s.keys G).bias ((m.album f).note s i) - z i)

/-! ## Handy lemmas -/

variable {m s} {x y z : m.Chart} {f : m.Tuning}

theorem Nearby.refl : m.Nearby s x x :=
  fun _ => by rw [sub_self]; exact .zero

theorem Nearby.symm (h : m.Nearby s x y) : m.Nearby s y x := by
  intro i; rw [← neg_sub]; exact (h i).neg

theorem Nearby.trans (h : m.Nearby s x y) (k : m.Nearby s y z) : m.Nearby s x z := by
  intro i
  simpa only [sub_add_sub_cancel] using (h i).add (k i)

theorem Job.nearby (hj : m.Job s y f) : m.Nearby s (m.chart s f) y := by
  intro i
  dprice s.weight_pos [hj.near i]

theorem Fixed.fastened (h : m.Fixed s x) : m.Fastened s x := by
  intro i hi; rw [h i hi, sub_self]; exact .zero

namespace Bench

theorem leg (h : m.Bench s x) (i) : (x i).Bounded s.pitchR := (h.pair i).fst

theorem move (h : m.Bench s x) (ly : Lifts y) (hy : m.Nearby s y x) :
    m.Bench s y := by
  have lt : s.pitchR < room s := by eprice [s.weight_pos]
  have pair (i) := (h.pair i).near lt (hy i) (hy _)
  have lip (i) := (pair i).fst.pitch_lip (h.leg i) (hy i)
  refine ⟨ly,pair, fun j k l hkl => ?_⟩
  have close (i u) : Price (room s - 3*s.pitchR)
      (((y i).pitch - (y u).pitch) - ((x i).pitch - (x u).pitch)) := by
    rw [sub_sub_sub_comm]
    exact (lip i).sub (lip u)
  dprice s.weight_pos [h.spaced j k l hkl, close (m.rig.tuner j k) (m.rig.tuner j l)]

end Bench

theorem Job.lifts_chart (hj : m.Job s y f) : Lifts (m.chart s f) :=
  .pair (.mul (.const _)
      (.add (.mul (.const _) hj.lifts.fst.fst) (.mul (.const _) hj.lifts.fst.snd)))
    (.mul (.const _) hj.lifts.fst.snd)

theorem Fastened.move (h : m.Fastened s x) (pc : Price 0 s.c)
    (bx : m.Bench s x) (by' : m.Bench s y)
    (hy : ∀ i, Price (s.fy (3.1 * s.e)) (y i - x i)) : m.Fastened s y := by
  intro i hi
  have lip := (by'.pair i).offset_lip (bx.pair i) (hy i) (hy _)
  have sm : Price (s.fy (3*s.e)) (m.poleGap s y i - m.poleGap s x i) := by
    rw [poleGap, poleGap, add_sub_add_left_eq_sub, ← mul_sub]
    dprice s.weight_pos [pc, lip]
  simpa only [sub_add_sub_cancel] using sm.add (h i hi)

/-- The preserved totals: spatial coordinates plus the cone ordinate. -/
structure Preserved (m : Shop) (x y : m.Chart) : Prop where
  coord : m.rig.readout y = m.rig.readout x
  cone : m.rig.readout (fun i => (y i).cone) = m.rig.readout (fun i => (x i).cone)

/-- At positive charge. -/
def spinTax (m : Shop) (s : Stage) (i : m.Wave) : K :=
  (m.voice i).spin * s.Ω + s.Φ * ((m.voice i).level + 1 / 2)

theorem baseKey_eq {i} (h : 0 < (x i).q) :
    s.baseKey (m.pipe x i) = -s.c * (x i).cone - m.spinTax s i := by
  unfold Plane.baseKey
  have hp : 0 < (m.pipe x i).q := h
  rw [abs_of_pos hp, div_self hp.ne', one_mul, mul_div_assoc, add_assoc, neg_add,
    ← sub_eq_add_neg, neg_mul]
  rfl

theorem key_readout (hx : ∀ i, 0 < (x i).q) (j) :
    m.rig.readout (fun i => s.baseKey (m.pipe x i)) j =
      -s.c * m.rig.readout (fun i => (x i).cone) j - m.rig.readout (m.spinTax s) j := by
  rw [funext (fun i => baseKey_eq (s := s) (hx i))]
  rw [Rig.readout, Rig.readout, Rig.readout]
  change _ = AddMonoidHom.mulLeft (-s.c) _ - _
  rw [Word.map_dot, ← Word.dot_sub]
  rfl

theorem Paid.move (h : m.Paid s x) (hp : m.Preserved x y)
    (hx : ∀ i, 0 < (x i).q) (hy : ∀ i, 0 < (y i).q) :
    m.Paid s y where
  coord j := by rw [hp.coord]; exact h.coord j
  twist j := by rw [key_readout hy, hp.cone, ← key_readout hx]; exact h.twist j

end Shop

/-! ## Counting local words

Only short *local* words (pitch diameter of price zero) have to
be considered for gaps. Locality need not be liftable, but we can
overcount using slightly enlarged bucket neighborhoods. Here is
the tablet of test words and the resulting bound. -/

open scoped ZoomCalc.Tablet

abbrev pad (s : Stage) := s.ny (s.v 241.65)⁻¹

def rangeZ (s : Stage) : Zed := Zed.floor (mon (-pad s))

namespace Shop

variable (m : Shop) (s : Stage)

def Zone (a : Ink m.Wave) : Prop :=
  a.card ≤ s.storeCap ∧
  ∀ i ∈ a, ∀ j ∈ a, |m.bucket i.2 - m.bucket j.2| ≤ rangeZ s

variable {m s}

omit [Request] [Design] [Forecast] in
private theorem forall_lifts {A B R S : Type} [Reps A R] [Reps B S] [Tabular B]
    {p : A → B → Prop} (h : Lifts (fun a : A × B => p a.1 a.2)) :
    Lifts (fun a => ∀ b, p a b) :=
  LiftsOn.all_tab (P := fun a => p a.1 a.2) (h.mono (Set.subset_univ _))

theorem Wired.zone_lifts (hw : m.Wired s) : Lifts (m.Zone s) := by
  apply LiftsOn.and
  · exact (LiftsOn.ms_card .id).standard (· ≤ s.storeCap)
  · apply forall_lifts
    apply LiftsOn.imp (.ms_mem (.fst .id) (.snd .id))
    apply forall_lifts
    apply LiftsOn.imp (.ms_mem (.fst (.fst .id)) (.snd .id))
    exact Zed.lifts_le (Zed.lifts_abs
      (.sub (hw.bucket_lifts.comp (.snd (.snd (.fst .id))) (Set.mapsTo_univ ..))
        (hw.bucket_lifts.comp (.snd (.snd .id)) (Set.mapsTo_univ ..)))) (.const _)

omit [Request] [Design] [Forecast] in
private theorem cover {A B R S : Type} [Reps A R] [Reps B S] [DiscreteZ B]
    {p : B → Prop} {b : K} (hp : Lifts p) (hn : ∃ x, p x)
    (h : TabBound A b) {f : A → B} (hf : Lifts f)
    (hs : ∀ x, p x → x ∈ Set.range f) :
    TabBound (Subtype p) b := by
  classical
  obtain ⟨x,hx⟩ := hn
  let g (a : A) := if p (f a) then f a else x
  have hg (a) : p (g a) := by unfold g; split <;> assumption
  have hl : Lifts g := (hp.comp hf (Set.mapsTo_univ ..)).if_then_else hf (.const _)
  refine h.of_surj (hl.subtype_mk hg) ?_
  rintro ⟨w,hw⟩
  obtain ⟨a,rfl⟩ := hs w hw
  exact ⟨a,Subtype.ext (ite_eq_left hw)⟩

omit [Zoom] [Request] [Design] [Forecast] in
private theorem ink_cover {A B : Type} (f : A → B) (a : Ink B)
    (h : ∀ i ∈ a, i.2 ∈ Set.range f) : a ∈ Set.range (Ink.push f) := by
  induction a using Multiset.induction with
  | empty => exact ⟨0,Ink.push_zero f⟩
  | cons i a ih =>
    obtain ⟨u,i⟩ := i
    obtain ⟨q,rfl⟩ := ih (fun j hj => h j (Multiset.mem_cons_of_mem hj))
    obtain ⟨k,hk⟩ := h (u,i) (Multiset.mem_cons_self ..)
    change f k = i at hk
    subst i
    exact ⟨_,Ink.push_cons f (u,k) q⟩

private theorem zone_bound {D : Tablet} (hw : m.Wired s) {stamp : m.Wave → D}
    (hl : Lifts stamp)
    (hi : Function.Injective (fun i => (m.bucket i, stamp i))) :
    TabBound (Subtype (m.Zone s))
      (1 + tabCard m.Wave *
        ((tabCard ℤˣ * (tabCard (rangeZ s).set * tabCard D) + 1)^s.storeCap)) := by
  let index := fun i => (m.bucket i, stamp i)
  let Name := (rangeZ s).set × D
  let Pack := {q : Ink Name // q.card ≤ s.storeCap}
  let wave (x : m.Wave) (p : Name) :=
    Function.extend index id (fun _ => x) (p.1.val + m.bucket x,p.2)
  have hf : Lifts (fun q : m.Wave × Pack => Ink.push (wave q.1) q.2) := by
    apply LiftsOn.ink_push (.val (.snd .id))
    exact LiftsOn.extension (g := fun _ => id) (h := fun (p : (_ × _) × _) _ => p.1.1)
      (.pair hw.bucket_lifts hl) hi (.snd .id) (.fst (.fst .id))
      (.pair (.add (.val (.fst (.snd .id)))
        (hw.bucket_lifts.comp (.fst (.fst .id)) (Set.mapsTo_univ ..))) (.snd (.snd .id)))
  refine cover hw.zone_lifts ⟨0,by simp [Zone]⟩ ?_
    (lifts_sum_elim (A := Unit) (.const 0) hf) ?_
  · exact TabBound.unit.sum ((.exact _ : TabBound m.Wave _).prod
      (((TabBound.exact _).prod ((TabBound.exact _).prod (.exact _))).ms _))
  · rintro a ⟨hlen,hzone⟩
    by_cases h : a = 0
    · exact ⟨.inl (), h.symm⟩
    obtain ⟨i,hi'⟩ := Multiset.exists_mem_of_ne_zero h
    have hpre (j) (hj : j ∈ a) : j.2 ∈ Set.range (wave i.2) := by
      refine ⟨(⟨_,hzone j hj i hi'⟩,stamp j.2),?_⟩
      change Function.extend index _ _ ((_ - m.bucket i.2) + m.bucket i.2, stamp j.2) = _
      rw [sub_add_cancel]
      exact hi.extend_apply id _ j.2
    obtain ⟨q,hq⟩ := ink_cover _ a hpre
    rw [← hq, Ink.card_push] at hlen
    exact ⟨.inr (i.2,⟨q,hlen⟩), hq⟩

theorem Wired.zone_tab (hw : m.Wired s) : Tabular (Subtype (m.Zone s)) := by
  obtain ⟨_,_,_,hl,hi⟩ := hw.stamped
  exact (zone_bound hw hl hi).tabular

def Wired.zones (hw : m.Wired s) : Tablet :=
  letI := hw.zone_tab
  Tablet.of (Subtype (m.Zone s))

theorem Wired.price_zones (hw : m.Wired s)
    (h : Price (-s.volume) (tabCard m.Wave)) :
    Price (-2*s.volume) (tabCard hw.zones) := by
  obtain ⟨D,stamp,hD,hl,hi⟩ := hw.stamped
  let := hw.zone_tab
  refine Price.of_le ?_ tabCard_nonneg (zone_bound hw hl hi).bound
  have r0 : 0 ≤ rangeZ s := by
    rw [rangeZ, Zed.le_floor, Zed.val_zero]
    exact (mon_pos _).le
  have z : Price (-pad s) (tabCard (rangeZ s).set) := by
    rw [Zed.card_set, max_eq_left (by
      have : 0 ≤ (rangeZ s).val := by exact_mod_cast r0
      positivity)]
    have hp : Price (-pad s) (rangeZ s).val :=
      Price.of_le (by dprice s.weight_pos []) (by exact_mod_cast r0) (K.floor_le _)
    dprice s.weight_pos [hp]
  have signs : Price 0 (tabCard ℤˣ) := by rw [tabCard_fintype]; exact Price.natCast _
  have part : Price (-pad s)
      (tabCard ℤˣ * (tabCard (rangeZ s).set * tabCard D) + 1) := by
    dprice s.weight_pos [hD,z,signs]
  dprice s.weight_pos [h,part.pow s.storeCap]

theorem zone_of_close {a : Ink m.Wave} (hlen : a.card ≤ s.storeCap)
    (h : ∀ i ∈ a, ∀ j ∈ a, Price 0 ((m.bucket i.2).val - (m.bucket j.2).val)) :
    m.Zone s a := by
  refine ⟨hlen,fun i hi j hj => ?_⟩
  rw [rangeZ, Zed.le_floor, Zed.val_abs, Zed.val_sub]
  exact ((h i hi j hj).high (by eprice [s.weight_pos])).abs_lt_mon.le

end Shop

end Ext.J.Fab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
