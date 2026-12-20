module
public import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Universal
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Goal
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Sane

/-!
# Printer band in an outer venue
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.CT

open C02 Stamp Print

variable {P τ : Type} {ν : P → ℝ}
  {R : Rhythm ν} {D : Decor τ}

/-- Family of working printers realizing a venue. -/
structure Concert (V : Venue R Coord D) where
  tower : V.Towers
  U : Band R.outer V.w D
  works (a) : (U a).Works
  sane (a) : (U a).Sane
  tested (a : R.outer.Beat) : (U a).Tested (tower a.i a.v a.j)

attribute [instance] Concert.works Concert.sane

end OAI.NumberTheory.BSD.RADCOM.CT
