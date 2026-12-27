module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Coset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Axis


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set
open scoped ENNReal

namespace BSD.P2.Guard

/-- A point in a chart: a time label, or `none` for the pin.
Parameters common to the chart, notably the place of the pin, are suppressed. -/
abbrev Point (F : Level) := Option F.Time

variable {F : Level}

def radius : Point F → ℝ≥0∞
  | none => ⊤
  | some x => .ofReal (Real.exp x.t)

/-- Thickens a set of labels by the pin. -/
def points (s : Set F.Time) : Set (Point F) :=
  insert none (some '' s)

variable (w : FPlace F)

/-- Deck period length. -/
def period : ℝ := Real.log w.p.val

/-- Cardinality of inertia. -/
def index : ℕ := Nat.card (w.inertiaOver ℚ)

/-- Deck translations (on the right). -/
def deck : Set F.Time :=
  {x | ∃ k : ℤ, x.t = k * period w ∧ x.g ∈ w.frobCoset ℚ k}

/-- Deck translations form a group. -/
def deckGroup : Subgroup F.Time where
  carrier := deck w
  one_mem' := ⟨0, by simp, by simp⟩
  mul_mem' := by
    rintro x y ⟨n,hxn,hx⟩ ⟨m,hym,hy⟩
    exact ⟨n+m, by simp [hxn, hym, add_mul], w.mul_mem_frobCoset ℚ hx hy⟩
  inv_mem' := by
    rintro x ⟨n,hxn,hx⟩
    exact ⟨-n, by simp [hxn], w.inv_mem_frobCoset ℚ hx⟩

def SameOrbit (x y : F.Time) : Prop := x⁻¹ * y ∈ deck w

def orbit (x : F.Time) : Set F.Time := {y | SameOrbit w x y}

/-- Upper indices giving a nonzero integrand in the wild correction. -/
def indices : Point F → Point F → Set ℝ
  | some x, some y => {u | 0 < u ∧ x.t = y.t ∧ x.g⁻¹ * y.g ∈ w.upper ℚ u}
  | _, _ => ∅

/-- Reciprocal upper-group cardinality. -/
def density (u : ℝ) : ℝ≥0∞ := (Nat.card (w.upper ℚ u) : ℝ≥0∞)⁻¹

/-- Finite-place similarity. For cost tests only on the same deck orbit (thickened by
the pin). The formula also gives infinity on the diagonal: if the point
is the pin this follows from the first term; for a time label from the
second, since beyond the last upper break the integrand is 1. -/
def M (x y : Point F) : ℝ≥0∞ :=
  ENNReal.ofReal (period w) * min (radius x) (radius y) *
    ((index w : ℝ≥0∞)⁻¹ + ∫⁻ u in indices w x y, density w u)

/-- Infinite chart oriented with `g` positive. -/
def chart (v : IPlace F) (g : F.G) : Set F.Time :=
  {x | x.g = g ∨ x.g = g * v.conjOver ℚ}

open Classical in
/-- Signed archimedean coordinate. -/
def coord (g : F.G) : Point F → ℝ
  | none => 0
  | some x => if x.g = g then Real.exp (-x.t) else -Real.exp (-x.t)

end BSD.P2.Guard

end OAI.NumberTheory.BirchSwinnertonDyer
