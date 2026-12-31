module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pole.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Expense
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Radius

/-!
# Pulse gauge axioms for finite rectangular stages
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (E : Point) {V : Type} [AddCommGroup V] [Module E.R V]

def boxWidth (b : ℕ → ℝ) (d : ℕ →₀ Pole K) (i : ℕ) : ℝ :=
  b i + Pole.width (d i)

def boxVol (b : ℕ → ℝ) (d : ℕ →₀ Pole K) : ℝ :=
  ∏ᶠ i, max (boxWidth b d i) 0 / b i

def BoxHigh (b : ℕ → ℝ) (d : ℕ →₀ Pole K) : Prop :=
  ∀ i, 0 ≤ boxWidth b d i

/-- Bounds on a rectangular gauge (ambient version).
Only nonnegative-width boxes and radii ≥1 matter.

* Strict widening.
* Unary disjoint critical patching: say a pulse `x` reads, at each mark `p` on a unary
  grid, like a low pulse after a mark-dependent unary widening away from the mark.
  Then `x` itself is low up to a polynomial inflation, after paying an entropy
  cost proportional to volume. -/
structure Swatch
    (b : ℕ → ℝ) (X : (ℕ →₀ Pole K) → Submodule E.R V)
    (m : ℕ) (C : ℝ) (low : (ℕ →₀ Pole K) → ℝ → Set V) : Prop where
  one_le : 1 ≤ C
  mem {d} (hd : BoxHigh b d) {r : ℝ} (hr : 1 ≤ r) ⦃x⦄ : x ∈ low d r → x ∈ X d
  larger {d d'} (hd : BoxHigh b d) (h : d ≤ d') {r : ℝ} (hr : 1 ≤ r) :
    low d r ⊆ low d' r
  ball {d} (hd : BoxHigh b d) : Expense.Ball E (low d)
  radius {d} (hd : BoxHigh b d) :
    Radius E m (boxVol b d) C (fun r => {x : X d | (x : V) ∈ low d r})
  patch {d} (hd : BoxHigh b d) (i : ℕ)
    {g} (hg : Grid.Apart g) (hc : Pole.width (Grid.whole g) = boxWidth b d i)
    {r : ℝ} (hr : 1 ≤ r) (x : V) (hx : x ∈ X d)
    (read : ∀ p ∈ g, ∃ (a : Pole K) (y : V), a ⊓ p = 0 ∧
      y ∈ low (d + Finsupp.single i a) r ∧
      x - y ∈ X (d + Finsupp.single i a - Finsupp.single i p))
    {H : ℝ} (hH : 2 ≤ H) :
    E.Force (C * boxVol b d / H) (fun t => t • x ∈ low d (H ^ C * r))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
