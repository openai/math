module

public import OAI.NumberTheory.Langlands.EdgeTower
public import OAI.NumberTheory.Langlands.BlochKato.TP.TapeLaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Flare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Beacon
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave

/-!
# Arithmetic tape API for Script
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve

/-- Arithmetic conclusions from the edge costs, for populating
the tower rectangles and their marks. Also use
`Desire.exists_rises`, `Desire.Rises.sound`. -/
class TapeAPI : Prop extends PriorAPI where
  get [HaveLevelContact] {B : Base} [B.Valid] (T : Tower B) [T.Valid] {R : Rates T.K} :
    T.EdgeCosts R → TicketBook R ∧ Flare R ∧ BeaconLaw T

end OAI.NumberTheory.Langlands.BlochKato.TP
