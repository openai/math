module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Bundles

/-!
# Quantitative growth hypothesis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L V : Type*} [RankLat L] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [One V] [LE V]

/-- Degree laws with a growth bound. -/
structure EBound (d : Deg L V) (c : ℝ) : Prop extends d.EBase where
  nonneg : 0 ≤ c
  bound : ∀ x : F L, d.FinReg x → d.fd x ≤ (c * size x) • (1 : V)

end OAI.NumberTheory.BSD.RADCOM.Deg
