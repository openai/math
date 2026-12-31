module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsPalette
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

/-!
# Base palettes

Paper 5: for stocks of a fixed shape we use stars as palettes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply

variable {F : Type} [Field F] [NumberField F] {g : Config F} {I J : Type}

/-- Star at a single slot. -/
@[ext] structure Spark (g : Config F) where
  slot : ℕ
  center : g.clock.Color
  star : g.clock.Star

namespace Spark

variable (b : Spark g)

/-- Shape of the palette. -/
abbrev face : Face := b.star.face b.slot

/-- Central name in its slot. -/
def hub : Col := (b.slot, b.star.hub)

/-- Colors (reuses star colors even outside the face). -/
def colors (a : Col) : g.clock.Color := b.star.nameColor b.center a.2

/-- All its colors satisfy a property. -/
def All (P : g.clock.Color → Prop) : Prop := ∀ a, P (b.colors a)

/-- Suitability as a starting palette. -/
structure Short : Prop where
  short : b.All (g.d.Short g.clock)
  rat : b.All g.clock.RatLen

/-- As a ramp. -/
abbrev ramp (I : Type) : Ramp g.clock I := b.star.ramp b.slot (fun _ => b.center)

/-- As a palette. -/
abbrev palette (u : UFrame I) : Palette g.clock u := (b.ramp I).palette u

/-- Turn its colors (rotate clocks by leg shifts). -/
def atTurn (r : g.d.Leg → ℝ) : Spark g :=
  { b with center := g.clock.shift r b.center }

/-- Varying turns. -/
abbrev spin (u : UFrame I) (r : I → g.d.Leg → ℝ) : Palette g.clock u :=
  b.star.palette u b.slot fun i => g.clock.shift (r i) b.center

end Spark

end OAI.NumberTheory.Langlands.ArithmeticShtukas
