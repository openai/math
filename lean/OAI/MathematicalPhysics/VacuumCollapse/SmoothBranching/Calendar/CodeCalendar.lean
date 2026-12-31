module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Calendar

This file fixes the calendar used in the final calibration and evolution.
See Vb (especially Vb2, Vb3.1), Vg1; for stacks see also Cg2.1.

Slight changes in arithmetic:
* year exponents multiples of 256;
* 1/16 instead of 1/10 in the plate-spacing exponent;
* choose `u + 1` (preparation length plus one) simply by multiplication,
  not minimality;
* use identical slip counts within a bank and year.

Calendar coordinates have several units. Smallest to biggest:

* cycle: one period;
* atom: a fixed number of cycles depending on year;
* stack: 6 r atoms;
* macro: fixed number of groups of m stacks;
* plate: contiguous macros with one ticket;
* year.

Time runs from negative to positive through year zero; we use signed
indices for cycles, stacks and macros. Calendar origin year 0, plate 0,
is harmlessly extended to include all negative times. `start` denotes a
nominal boundary (so year-zero `start` = 0 by convention). No asymptotic
requirements concern year zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

noncomputable section

/-- The data specifying a calendar grid. -/
structure Calendar where
  /-- Optional frozen-year variant (VI): repeat year y, plate 1,
  middle-slot step for the whole timeline. Formal calendar indices
  (`firstMacro`, `tick`, etc.) still exist but need not describe
  actual plates/steps. -/
  stop : Option ℕ := none
  /-- Year-base coefficient; exponent in year y is 256 b y. -/
  b : ℕ
  /-- Cycle duration. -/
  P : ℝ
  /-- One sixth of the atoms per stack. -/
  r : ℕ
  /-- Stacks per group. -/
  m : ℕ
  /-- Groups per macro. -/
  groups : ℕ
  /-- Cycles per atom. -/
  slip : ℕ → ℕ
  b_pos : 0 < b
  P_pos : 0 < P
  r_pos : 0 < r
  m_pos : 0 < m
  groups_pos : 0 < groups
  slip_pos (y) : 0 < slip y

namespace Calendar

variable (c : Calendar)

/-- Running (unfrozen) calendar. -/
class Runs : Prop where
  stop_eq : c.stop = none

@[expose] def thaw : Calendar := { c with stop := none }

instance : c.thaw.Runs := ⟨rfl⟩

theorem stop_none [c.Runs] : c.stop = none := Runs.stop_eq

theorem mode : (∃ y, c.stop = some y) ∨ c.Runs := by
  cases h : c.stop with
  | none => exact Or.inr ⟨h⟩
  | some y => exact Or.inl ⟨y, rfl⟩

/- Keep the large powers unexposed. -/

/-- Exponent unit, b times year. -/
@[expose] def level (y : ℕ) : ℕ := c.b * y

def baseAux (b y : ℕ) : ℕ := 2 ^ (b * y)

def macrosAux (b y : ℕ) : ℕ := 2 ^ (baseAux b y ^ 16)

def divisionsAux (b y : ℕ) : ℕ := 2 ^ ((b * y) ^ 3)

/-- Basic power of two for the year; its 256th power is inverse wavelength. -/
@[expose] def base (y : ℕ) : ℕ := baseAux c.b y

/-- Macros per ordinary plate. -/
@[expose] def M (y : ℕ) : ℕ := macrosAux c.b y

/-- Interpolation divisions in each of the 8 stages. -/
@[expose] def divisions (y : ℕ) : ℕ := divisionsAux c.b y

theorem base_eq (y) : c.base y = 2 ^ c.level y := by
  rfl
theorem M_eq (y) : c.M y = 2 ^ (c.base y ^ 16) := by
  rfl
theorem divisions_eq (y) : c.divisions y = 2 ^ (c.level y ^ 3) := by
  rfl

@[expose] section

/-! ## Wavelength and durations -/

/-- Inverse wavelength. -/
def H (y : ℕ) : ℝ := (c.base y : ℝ) ^ 256

def h (y : ℕ) : ℝ := (c.H y)⁻¹

def L (y : ℕ) : ℝ := Real.log (c.H y)

def stackAtoms : ℕ := 6 * c.r

def stackCycles (y : ℕ) : ℕ := c.stackAtoms * c.slip y

def macroStacks : ℕ := c.groups * c.m

def macroAtoms : ℕ := c.macroStacks * c.stackAtoms

def macroCycles (y : ℕ) : ℕ := c.macroStacks * c.stackCycles y

def finalPlate (y : ℕ) : ℕ := 8 * c.divisions y

/-- Macros before send, relative to year beginning. -/
def beforeSend (y : ℕ) : ℕ := (c.finalPlate y + 1) * c.M y

/-- Macros in [send,swap). -/
def afterSend (y : ℕ) : ℕ := 1 + c.M (y+1) * c.macroCycles (y+1)

def yearMacros (y : ℕ) : ℕ := c.beforeSend y + c.afterSend y

def yearCycles (y : ℕ) : ℕ := c.yearMacros y * c.macroCycles y

/-- Preparation steps (receiver), i.e. `u`. -/
def prep (y : ℕ) : ℕ := c.M y * c.macroCycles (y - 1) - 1

/-! ## Indexing

All `Of` maps are from one index to a coarser one. In the other
direction (going to finer units) we give nominal start boundaries.
-/

/-- Start of year (in cycles). -/
def start (y : ℕ) : ℤ := ∑ j ∈ Finset.range y, (c.yearCycles j : ℤ)

/-- Start of year (in macros). -/
def startMacro (y : ℕ) : ℤ := ∑ j ∈ Finset.range y, (c.yearMacros j : ℤ)

/-- Start of year (in stacks). -/
def startStack (y : ℕ) : ℤ := c.startMacro y * c.macroStacks

def yearOfMacro (a : ℤ) : ℕ := c.stop.getD (sSup {y | c.startMacro y ≤ a})

def macroOfStack (k : ℤ) : ℤ := k / c.macroStacks

def yearOfStack (k : ℤ) : ℕ := c.yearOfMacro (c.macroOfStack k)

/-- Start of stack (in cycles). -/
def stackCycle (k : ℤ) : ℤ :=
  let y := c.yearOfStack k
  c.start y + (k - c.startStack y) * c.stackCycles y

def stackOfCycle (i : ℤ) : ℤ := sSup {k | c.stackCycle k ≤ i}

/-- Start of macro (in cycles). -/
def macroCycle (a : ℤ) : ℤ :=
  let y := c.yearOfMacro a
  c.start y + (a - c.startMacro y) * c.macroCycles y

def macroOfCycle (i : ℤ) : ℤ := c.macroOfStack (c.stackOfCycle i)

def yearOfCycle (i : ℤ) : ℕ := c.yearOfMacro (c.macroOfCycle i)

/-- Start of cycle (in chamber time). -/
def time (i : ℤ) : ℝ := i * c.P

def cycle (t : ℝ) : ℤ := ⌊t / c.P⌋

def year (t : ℝ) : ℕ := c.yearOfCycle (c.cycle t)

/-! ## Playback and print scheduling -/

/-- The cycle where writes are made from within stack k.
These prepare the playback of stack k+m. -/
def write (k : ℤ) : ℤ :=
  c.stackCycle k + 2 * c.r * c.slip (c.yearOfStack k)

/-- Check cycle within stack k (for playback of stack k+m). -/
def check (k : ℤ) : ℤ :=
  c.stackCycle k + 3 * c.r * c.slip (c.yearOfStack k)

/-- The writing bank for the year. -/
def bank (y : ℕ) : Bool := y % 2 == 1

/-- Plate index within `yearOfMacro a`. -/
def plateOfMacro (a : ℤ) : ℕ :=
  let y := c.yearOfMacro a
  if c.stop.isSome then 1 else min ((a - c.startMacro y).toNat / c.M y) (c.finalPlate y)

def plateOfCycle (i : ℤ) : ℕ := c.plateOfMacro (c.macroOfCycle i)

def firstMacro (y p : ℕ) : ℤ := c.startMacro y + p * (c.M y : ℤ)

def lastMacro (y p : ℕ) : ℤ :=
  if p < c.finalPlate y then c.firstMacro y (p + 1) - 1 else c.startMacro (y + 1) - 1

/-- Request slot: 0 first, 1 middle, 2 last in plate. -/
def slot (a : ℤ) : Fin 3 :=
  let y := c.yearOfMacro a
  let p := c.plateOfMacro a
  if c.stop.isSome then 1 else
    if a = c.firstMacro y p then 0 else if a = c.lastMacro y p then 2 else 1

/-- Step time (cycle). Here the step index is relative to *year start*,
i.e. `p` in Vg1. Negative indices are needed for preparation. -/
def step (y : ℕ) (p : ℤ) : ℤ := c.start y + p * (c.macroCycles y : ℤ)

/-- Send step time (cycle). -/
def send (y : ℕ) : ℤ := c.step y (c.beforeSend y)

/-- Land step time (cycle): used from year 1 onwards. -/
def land (y : ℕ) : ℤ := c.step y (-(c.prep y : ℤ))

/-- CA update time (cycle), indexed by ticks since land. -/
def tick (y i : ℕ) : ℤ := c.step y ((i : ℤ) - c.prep y)

/-- The powered span for year y includes its own year and the
immediately adjacent plates (in previous and next years). This says
year z plate p belongs to that span; used on existing plate indices. -/
def Span (y z p : ℕ) : Prop :=
  z = y ∨ (z + 1 = y ∧ p = c.finalPlate z) ∨ (y + 1 = z ∧ p = 0)

def active (y : ℕ) (i : ℤ) : Prop :=
  c.Span y (c.yearOfCycle i) (c.plateOfCycle i)

end

section

variable {y : ℕ} (h : c.stop = some y)
include h

lemma yearOfMacro_stop (a) : c.yearOfMacro a = y := by rw [yearOfMacro, h]; rfl
lemma yearOfStack_stop (k) : c.yearOfStack k = y := c.yearOfMacro_stop h _
lemma yearOfCycle_stop (i) : c.yearOfCycle i = y := c.yearOfMacro_stop h _
lemma year_stop (t) : c.year t = y := c.yearOfCycle_stop h _
lemma plateOfMacro_stop (a) : c.plateOfMacro a = 1 := by rw [plateOfMacro, h]; rfl
lemma plateOfCycle_stop (i) : c.plateOfCycle i = 1 := c.plateOfMacro_stop h _
lemma slot_stop (a) : c.slot a = 1 := by rw [slot, h]; rfl

end

section

variable [c.Runs]

lemma plateOfMacro_eq (a) : c.plateOfMacro a =
    min ((a - c.startMacro (c.yearOfMacro a)).toNat / c.M (c.yearOfMacro a))
      (c.finalPlate (c.yearOfMacro a)) := by rw [plateOfMacro, stop_none]; rfl

lemma slot_def (a) : c.slot a =
    if a = c.firstMacro (c.yearOfMacro a) (c.plateOfMacro a) then 0
    else if a = c.lastMacro (c.yearOfMacro a) (c.plateOfMacro a) then 2
    else 1 := by rw [slot, stop_none]; rfl

end

/-! ## Basic arithmetic -/

attribute [local irreducible] base M divisions

lemma base_pos (y) : 0 < c.base y := by rw [base_eq]; exact pow_pos (by decide) _

lemma M_pos (y) : 0 < c.M y := by rw [M_eq]; exact pow_pos (by decide) _

lemma one_lt_M (y) : 1 < c.M y := by
  rw [M_eq]
  exact one_lt_pow₀ (by decide) (pow_pos (c.base_pos _) _).ne'

lemma divisions_pos (y) : 0 < c.divisions y := by
  rw [divisions_eq]
  exact pow_pos (by decide) _

lemma H_pos (y) : 0 < c.H y := pow_pos (Nat.cast_pos.mpr (c.base_pos _)) _

lemma h_pos (y) : 0 < c.h y := inv_pos.mpr (c.H_pos y)

lemma L_eq (y) : c.L y = 256 * (c.b : ℝ) * Real.log 2 * y := by
  rw [L, H, Real.log_pow, base_eq, Nat.cast_pow, Real.log_pow, level, Nat.cast_mul]
  push_cast
  simp only [mul_comm, mul_left_comm, mul_assoc]

lemma stackAtoms_pos : 0 < c.stackAtoms := Nat.mul_pos (by decide) c.r_pos

lemma stackCycles_pos (y) : 0 < c.stackCycles y :=
  Nat.mul_pos c.stackAtoms_pos (c.slip_pos y)

lemma macroStacks_pos : 0 < c.macroStacks := Nat.mul_pos c.groups_pos c.m_pos

lemma macroAtoms_pos : 0 < c.macroAtoms := Nat.mul_pos c.macroStacks_pos c.stackAtoms_pos

lemma macroCycles_pos (y) : 0 < c.macroCycles y :=
  Nat.mul_pos c.macroStacks_pos (c.stackCycles_pos y)

lemma finalPlate_pos (y) : 0 < c.finalPlate y := Nat.mul_pos (by decide) (c.divisions_pos y)

lemma beforeSend_pos (y) : 0 < c.beforeSend y := Nat.mul_pos (Nat.succ_pos _) (c.M_pos y)

lemma afterSend_pos (y) : 0 < c.afterSend y := Nat.add_pos_left (by decide) _

lemma yearMacros_pos (y) : 0 < c.yearMacros y := Nat.add_pos_left (c.beforeSend_pos y) _

lemma yearCycles_pos (y) : 0 < c.yearCycles y :=
  Nat.mul_pos (c.yearMacros_pos y) (c.macroCycles_pos y)

lemma prep_add_one (y) : c.prep y + 1 = c.M y * c.macroCycles (y - 1) :=
  Nat.sub_add_cancel (Nat.mul_pos (c.M_pos y) (c.macroCycles_pos _))

lemma prep_pos (y) : 0 < c.prep y :=
  Nat.sub_pos_of_lt ((c.one_lt_M _).trans_le (Nat.le_mul_of_pos_right _ (c.macroCycles_pos _)))

end Calendar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
