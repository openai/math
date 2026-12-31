module

public import OAI.NumberTheory.Langlands.StepProfile.FoldDefs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Phase rows

Metadata for a place over `p` in a finite Galois label field. A row is an inertia orbit.
As in `StepProfile.FoldDefs`, circle coordinate is minus log radius; adding `L = log p` is
accompanied by acting by **inverse** arithmetic Frobenius on rows. A circle (orbit of
rows) has length `f * L`. Occupation per coordinate uses counting measure on labels,
not probability. Contacts are pairwise valuations before scaling by inverse radius,
in natural-log units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

universe u v

open Classical in
/-- Add labels in each fiber separately. Use with a finite label type `G`. -/
def StepProfile.lump {G : Type u} {H : Type v} (x : StepProfile G) (π : G → H) :
    StepProfile H where
  toFun s h := ∑' g, if π g = h then x s g else 0
  compactStep' :=
    x.compactStep.map (fun f h => ∑' g, if π g = h then f g else 0) (by funext; simp)
  nonneg' s h := tsum_nonneg (fun g => by split; exact x.nonneg ..; exact le_rfl)

/-- Data to fold with, usually with a finite nonempty `G`. Laws in `PhaseData.Valid`. -/
structure PhaseData (G : Type u) where
  Row : Type u
  [finite_row : Finite Row]
  row : G → Row
  step : Equiv.Perm Row
  e : ℕ
  f : ℕ
  L : ℝ
  /-- For distinct labels in the same row: `-log ‖g(π) - h(π)‖`. Else zero. -/
  contact : G → G → ℝ

attribute [instance] PhaseData.finite_row

namespace PhaseData

variable {G : Type u} (P : PhaseData G)

structure Valid : Prop where
  L_bound : 1 / 2 ≤ P.L
  e_pos : 0 < P.e
  f_pos : 0 < P.f
  row_surj : Function.Surjective P.row
  card_fiber (r : P.Row) : Nat.card {g | P.row g = r} = P.e
  period (r : P.Row) (i : ℤ) : (P.step ^ i) r = r ↔ ↑P.f ∣ i
  contact_symm (g h) : P.contact g h = P.contact h g
  contact_self (g) : P.contact g g = 0
  contact_off {g h} : P.row g ≠ P.row h → P.contact g h = 0
  contact_nonneg (g h) : 0 ≤ P.contact g h
  contact_lower {g h} : g ≠ h → P.row g = P.row h → P.L / P.e ≤ P.contact g h

/-- Same circle. -/
def Rel (r t : P.Row) : Prop := ∃ i : ℤ, (P.step ^ i) r = t

/-- Sum by row, before identifying modulo the shift. -/
def raw (x : StepProfile G) : StepProfile P.Row := x.lump P.row

/-- Folded occupation. -/
def fold (x : StepProfile G) : ℝ → P.Row → ℝ :=
  (P.raw x).fold P.L P.step

/-- Peak occupation, a function of rows constant on each circle. -/
def peak (x : StepProfile G) (r : P.Row) : ℝ := ⨆ s, P.fold x s r

/-- Width cost in normalized units: integral of peak over all circles, divided by
the number of labels. This is distinct from the vertical cost `StepProfile.cost`
(the first exponential moment). -/
def cost (x : StepProfile G) : ℝ :=
  (∑' r, P.peak x r) * P.L / Nat.card G

end PhaseData

end OAI.NumberTheory.Langlands
