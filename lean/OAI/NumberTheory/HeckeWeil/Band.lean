module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil

/-- A finite interval (usually in log coordinates). Endpoints unrestricted:
include a `Valid` assumption to require positive length. -/
@[ext] structure Band where
  lo : ℝ
  hi : ℝ
  deriving Inhabited

namespace Band

variable (I J : Band) (c : ℝ)

/-- Log-length -/
def len := I.hi - I.lo

/-- Left slope -/
def u := Real.exp I.lo

/-- Exponential integral -/
def mass := Real.exp I.hi - I.u

/-- Positive length. -/
def Valid := I.lo < I.hi

/-- Endpoint order for containment. -/
def sub := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

/-- Endpoint order for separation (may touch). -/
def Apart := I.hi ≤ J.lo ∨ J.hi ≤ I.lo

/-- Half-open support -/
def support := Set.Ico I.lo I.hi

/-- Translate by `c`. -/
def shift : Band := ⟨I.lo + c, I.hi + c⟩

/-- Interval of length `l` starting at `a`. -/
def fromLen (a l : ℝ) : Band := ⟨a, a + l⟩

@[simp] theorem pos_len : 0 < I.len ↔ I.Valid := sub_pos
theorem pos_u : 0 < I.u := Real.exp_pos _
@[simp] theorem pos_mass : 0 < I.mass ↔ I.Valid := sub_pos.trans Real.exp_lt_exp

@[simp] theorem shift_lo : (I.shift c).lo = I.lo + c := rfl
@[simp] theorem shift_hi : (I.shift c).hi = I.hi + c := rfl
@[simp] theorem shift_len : (I.shift c).len = I.len := by simp [len]
@[simp] theorem shift_valid : (I.shift c).Valid ↔ I.Valid := by simp [Valid]
@[simp] theorem shift_sub : (I.shift c).sub (J.shift c) ↔ I.sub J := by simp [sub]
@[simp] theorem shift_apart : (I.shift c).Apart (J.shift c) ↔ I.Apart J := by simp [Apart]

theorem shift_u : (I.shift c).u = I.u * Real.exp c := Real.exp_add _ _
theorem shift_mass : (I.shift c).mass = I.mass * Real.exp c := by
  simp [mass, Real.exp_add, shift_u, sub_mul]

@[simp] theorem shift_zero : I.shift 0 = I := by ext <;> simp
theorem shift_shift (d) : (I.shift c).shift d = I.shift (c + d) := by ext <;> simp [add_assoc]

@[simp] theorem fromLen_lo (a l) : (fromLen a l).lo = a := rfl
@[simp] theorem fromLen_hi (a l) : (fromLen a l).hi = a + l := rfl
@[simp] theorem fromLen_len (a l) : (fromLen a l).len = l := by simp [len]

@[simp] theorem sub_refl : I.sub I := ⟨le_rfl, le_rfl⟩

end Band

/-- A band with a width `w` (think constant multiplicity over the interval). -/
@[ext] structure Slot extends Band where
  w : ℝ
  deriving Inhabited

instance : Coe Slot Band := ⟨Slot.toBand⟩

namespace Slot

variable (s : Slot)

/-- Nominal rank -/
def r := s.w * s.len

/-- Degree -/
def d (fielddeg : ℝ) := s.w / fielddeg * s.mass

/-- Shift as a slot -/
def shift (c : ℝ) : Slot := ⟨s.toBand.shift c, s.w⟩

@[simp] theorem shift_band (c) : (s.shift c).toBand = s.toBand.shift c := rfl
@[simp] theorem shift_w (c) : (s.shift c).w = s.w := rfl
@[simp] theorem shift_r (c) : (s.shift c).r = s.r := by simp [r]

end Slot

end OAI.NumberTheory.HeckeWeil
