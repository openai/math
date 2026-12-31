module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

/-!
# Absolute and relative clocks

Clock conditions for the low and high lists of Paper 5. See `face:color`.
Log clocks on high axes before specialization can be negative; all regular (absolute)
clocks are positive.

Chamber conditions and shifts are in `OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

open LatticeModifications

variable {n : ℕ} {Emb : Type} (d : Lists n Emb)

/-- Extend by zero on low legs. -/
def highOnly {G : Type*} [Zero G] (s : d.High → G) : d.Leg → G := Sum.elim 0 s

/-- The fold in original order with specified turns on the high legs,
the low legs unshifted. -/
def highFold (k : d.High → ℤ) : Fold d.Leg where
  turn := d.highOnly k
  order := d.order
  nodup := by exact d.nodup_order
  mem := by exact d.mem_order

/-- Shift vector for whole periods on high legs. -/
def highLag (p : ℕ) (k : d.High → ℤ) : d.Leg → ℝ :=
  (d.highFold k).lag p

variable (c : ClockData d.Leg)

/-- Packet-relative clocks. -/
structure Packets {A : Type*} (axis : d.High → A) (t : c.Color) : Prop where
  basic : c.Basic t
  low_order : ∀ i k : d.Low, i < k → c.Before t (.inl i) (.inl k)
  low (i j) : c.time t (.inl (.inl i)) j ∈ Set.Ioo 0 (1 / 2)
  high_order : ∀ i k : d.High, i < k → axis i = axis k → c.Before t (.inr i) (.inr k)

/-- Regular absolute clocks. -/
structure Regular (t : c.Color) : Prop where
  strict : c.Strict d.order t
  pos : ∀ j, 0 < t j
  low_lt (i j) : c.time t (.inl (.inl i)) j < 1 / 2

/-- Regular absolute clocks in an open bounded range (for regular comparison).
Prepare at an auxiliary split prime with period at least `B`. -/
structure Range (B : ℝ) (t : c.Color) : Prop where
  regular : d.Regular c t
  lt : ∀ j, t j < B

/-- Short regular clocks. -/
def Short (t : c.Color) : Prop :=
  d.Range c (1 / 2) t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
