module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Object
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Iter

/-!
# Deck notation
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

variable (X : Shore R)

/-- Tide after changing scalars to Λ. -/
abbrev deck := X.toXTide.push R.W.extend

/-- Integral lane/layer object. -/
abbrev step := X.toXTide.layer (Raw.pack _)

abbrev Chart := X.deck.toTide.Atlas
abbrev QChart := X.rational.Atlas
abbrev QPilot := X.toXTide.Pilot (Raw.pack _) (rat R)

variable {X}

abbrev QChart.chart (A : X.QChart) : X.Chart :=
  Tide.Atlas.iter (Raw.baseChange R.W.aqΛ) A

abbrev QPilot.echo (p : X.QPilot) : X.toXTide.Pilot (Raw.pack _) R.W.extend :=
  p.iter (Raw.baseChange R.W.aqΛ)

abbrev QPilot.chart (p : X.QPilot) : X.Chart := p.echo.atlas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
