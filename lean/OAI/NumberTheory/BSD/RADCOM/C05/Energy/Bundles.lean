module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Defs

/-!
# Packages of energy hypotheses

Scalar `d.EFin` (finite energy), `d.EGood` (also closed).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L : Type*} [RankLat L] (d : Deg L ℝ)

/-- The degree has regular endpoints, is supermodular, and has finite energy. -/
structure EFin : Prop extends d.EBase where
  small : d.Small

/-- In addition, the hypograph is closed. -/
structure EGood : Prop extends d.EFin where
  closed : d.EClosed

end OAI.NumberTheory.BSD.RADCOM.Deg
