module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Request
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Alpha

/-!
# Core definitions of ridge comparison (measurements:N:ridge)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Horiz

open Filter NumberField Thin
open scoped Topology

set_option autoImplicit false

open scoped RealInnerProductSpace
open Real (log)

/-- Constants (field/grid), thresholds. -/
structure Forecast where
  C : Prices
  ge (g) : 1 ≤ C g
  floor : Finset Nat.Primes → Grid → ℝ → ℝ → ℝ → ℕ

/-- Geometry parameters. -/
structure Sweep where
  E : Finset Nat.Primes
  P : Palette
  a : ℝ
  b : ℝ
  CI : ℝ
  J : ℕ
  q : ℕ
  N : ℕ
  v : Fin J → Plane
  M : Pole → ℝ

/-- Specification of slope bins and their allowances. -/
structure Bins where
  idx : Type
  [finite : Finite idx]
  [exists_idx : Nonempty idx]
  bin : idx → Bin

namespace Sweep

variable (w : Sweep)

def α (j : Fin w.J) := alpha w.J j.val

def width := log (w.b/w.a)
def nu := 1/w.a - 1/w.b
def arc := ∑ s, 1 / w.M s
def W := log w.N
def wedge (j : Fin w.J) (s : Pole) := Set.Ici (w.α j * w.M s)
def floor (F : Forecast) := F.floor w.E w.P.toGrid w.CI w.a w.b

structure Valid (F : Forecast) : Prop where
  two_mem : two ∈ w.E
  a_pos : 0 < w.a
  lt : w.a < w.b
  width_lt : w.width < log 2
  ci : 1 ≤ w.CI
  j_pos : 0 < w.J
  q_pos : 0 < w.q
  n_pos : 0 < w.N
  large : w.floor F ≤ min w.J w.q
  size : w.W ≤ w.CI * w.q
  dvd (p) : p ∈ w.E → p.val ^ w.q ∣ w.N
  wedge_lb (s) : 1 ≤ w.M s
  marks (j s x) : x ∈ w.wedge j s → ⟪w.v j, s.slice x⟫ ≤ w.CI * w.q * x

def req (b : Fin w.J → Bins) (j : Fin w.J) : Request where
  P := w.P
  a := w.α j * w.a
  b := w.α j * w.b
  q := w.q
  N := w.N
  v := w.v j
  wedge := w.wedge j
  idx := (b j).idx
  finite := (b j).finite
  bin := (b j).bin

/-- Request with its bin set. -/
def Good (b : Fin w.J → Bins) :=
  ∀ j, (w.req b j).Valid w.E

/-- Weighted total charge (divide by J for average). -/
def total (b : Fin w.J → Bins) (Y : ∀ j, (w.req b j).idx → Ridge.Report) :=
  ∑ j, (w.α j)^2 * (w.req b j).charge w.E.card (Y j)

/-- Target average. -/
def target (F : Forecast) : ℝ :=
  w.arc / 2 * (w.q * w.nu * (w.W + F.C w.P.toGrid * w.q / w.width^2))

def Strong (F : Forecast) (C : Prices) (b : Fin w.J → Bins) : Prop :=
    ∀ S : Album C w.P, ∃ Y,
      (∀ j, (w.req b j).Has S (Y j)) ∧ w.total b Y < w.J * w.target F

end Sweep

/-- Abstract goal with albums. -/
def ChartLaw (F : Forecast) (C : Prices) : Prop :=
  ∀ w : Sweep, w.Valid F → ∃ b, w.Good b ∧ w.Strong F C b

end Horiz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
