module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Numbers
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.SeamDefs

/-!
# Joint slot lengths with walls

This file states the lengths needed in Y, at a single context.
No finiteness hypotheses or lattice properties are part of this interface;
rather it specifies **which numbers** need to be computed at certain
lattice words. In applications, all subexpressions below have finite length.
-/

@[expose] public section
noncomputable section
open scoped NNReal
namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Pad

namespace Slot

variable {L : Type*} {Δ : Type}

/-- The base marking is represented by a single cut k (e.g., a sum).
`Marked` gives the sector lengths. In the `joint` clause the condition
`ok` governs admissible total wall costs. -/
structure Marked [CompleteLattice L] (len : L → ℝ) (W k : L)
    (wall : Δ → ℝ → L) (r : Rim) (v : ℝ) (ok : ℝ → Prop) : Prop where
  full : len W - len k = r.full v
  joint {ι : Type} [Fintype ι] [Nonempty ι] (η : ι → Δ) (s : ι → ℝ) :
    Function.Injective η → (∀ i, 0 ≤ s i) → ok (∑ i, s i) →
    len W - len (⨅ i, (k ⊔ wall (η i) (s i))) = r.basic v (∑ i, s i)

variable [CompleteLattice L]

/-- Base = seam. Individual wall costs. -/
structure Global (len : L → ℝ) (W seam : L) (wall : Δ → ℝ → L)
    (r : Rim) (ρ : Rate) : Prop where
  full : len W - len seam = ρ.full r
  individual (η : Δ) (t : ℝ) : 0 ≤ t → r.Admits ρ.τ t →
    len W - len (seam ⊔ wall η t) = ρ.loss r t

variable {P D : Type} [AddCommGroup P] [Lattice P]

/-- Required slot lengths on one box.
`pin` denotes wires with x-axis decrement, `Z` denotes the seam.
Blank means no marking and both active axes silent (markers of height zero). -/
structure Lengths (width : P → ℝ) (ready : D → Rate → Prop)
    (len : L → ℝ) (W : L) (pin : P → L) (Z : D → L) (wall : Δ → ℝ → L)
    (r : Rim) : Prop where
  blank (hx : r.hx = 0) (hy : r.hy = 0) (wide : r.Wide 0) :
    Marked len W ⊥ wall r (r.x * r.y) (fun t => t * r.hz ≤ r.z)
  unary {p} : r.hy = 0 → 0 ≤ p → (r.after (width p)).Wide 0 →
    Marked len W (pin p) wall r (width p * r.y) ((r.after (width p)).Admits 0)
  joint {d p ρ} : ready d ρ → 0 ≤ p → (r.after (width p)).Wide ρ.τ →
    Marked len W (pin p ⊔ Z d) wall r (width p * ρ.ν) ((r.after (width p)).Admits ρ.τ)
  seam {d ρ} : ready d ρ → r.Wide ρ.τ → Global len W (Z d) wall r ρ

/-- Choice of three distinct axes with marks. -/
structure Turn (V : Type) where
  x : ℕ
  y : ℕ
  z : ℕ
  u : V
  v : V
  w : V
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

variable {V : Type} [Module ℝ P]

def Turn.axes (g : Turn V) : Finset Axis := {.inl g.x, .inl g.y, .inl g.z}

def Turn.rim (g : Turn V) (A : Chart P) (w : Widths) (h : V → ℝ)
    (f : ℝ) (C : Cost P) : Rim where
  x := A.wide w (.inl g.x) C
  y := A.wide w (.inl g.y) C
  z := A.wide w (.inl g.z) C
  hx := h g.u
  hy := h g.v
  hz := h g.w
  f := A.rest w g.axes C * f

variable [SMul ℝ≥0 D]

/-- Globalized slot-length conditions. -/
def Correct (A : Chart P) (w : Widths)
    (c : Catalog D P) (m : Mix D V) (h : V → ℝ)
    (len : L → ℝ) (f : ℝ)
    (W : Cost P → L) (wall : Turn V → Cost P → Δ → ℝ → L) : Prop :=
  ∀ (g : Turn V), 0 < h g.w → ∀ C,
    Lengths A.width (fun d ρ => Ready c m h d g.u g.v ρ)
      len (W C) (fun p => W (C - poi g.x p))
      (fun d => c.seam W g.x g.y d C)
      (wall g C) (g.rim A w h f C)

end Slot
end OAI.NumberTheory.Langlands.BlochKato.TP
