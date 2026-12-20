module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Cell

/-!
# Grid of cuts indexed by boxes

Used for paired cones on a fixed ambient lattice interval and root box.
`Grid.Basic`: primal box kernels nested, exact splitting along bands.
`Grid.Uniform`: uniform length density.
`Grid.amount`: colength on a cell, for a family of kernels given on boxes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

/-- Grid data. -/
@[ext] structure Grid (L : Type*) where
  lo : L
  hi : L
  box : Box → L

namespace Grid
variable {L : Type*} [Lattice L]

/-- Grid law on a root box. -/
structure Basic (g : Grid L) (B : Box) : Prop where
  bound ⦃A : Box⦄ : A ≤ B → g.box A ∈ Set.Icc g.lo g.hi
  root : g.box B = g.lo
  zero ⦃A : Box⦄ : A ≤ B → A.h = 0 → g.box A = g.hi
  anti ⦃A A' : Box⦄ : A ≤ A' → A' ≤ B → g.box A' ≤ g.box A
  split_inf ⦃A l r : Box⦄ : A ≤ B → A.Bin l r → g.box l ⊓ g.box r = g.box A
  split_sup ⦃A l r : Box⦄ : A ≤ B → A.Bin l r → g.box l ⊔ g.box r = g.hi

/-- Uniform grid colengths with multiplier m. -/
structure Uniform (g : Grid L) (B : Box) (r : L → ℝ) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  mass ⦃A : Box⦄ : A ≤ B → r g.hi - r (g.box A) = m * A.mass

/-- Restrict a family to a cell. In applications `g.box A ≤ x A ≤ g.hi`. -/
def onCell (g : Grid L) (x : Box → L) (c : Cell) : L :=
  g.box c.floor ⊓ x c.box

/-- Cell colength. -/
def amount (g : Grid L) (r : L → ℝ) (x : Box → L) (c : Cell) : ℝ :=
  r (g.box c.floor) - r (g.onCell x c)

/-- Nested kernel family. -/
structure Nested (g : Grid L) (B : Box) (x : Box → L) : Prop where
  bound ⦃A : Box⦄ : A ≤ B → x A ∈ Set.Icc (g.box A) g.hi
  anti ⦃A A' : Box⦄ : A ≤ A' → A' ≤ B → x A' ≤ x A

/-- Splits exactly across bands. -/
def BandExact (B : Box) (x : Box → L) : Prop :=
  ∀ ⦃A l r : Box⦄, A ≤ B → A.Bin l r → x l ⊓ x r = x A

end Grid

end OAI.NumberTheory.BSD.RADCOM.Cones
