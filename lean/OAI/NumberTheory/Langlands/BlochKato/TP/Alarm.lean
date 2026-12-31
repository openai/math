module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Flare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Guarding
public import OAI.NumberTheory.Langlands.EdgeTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave

/-!
# Separator: native raw sharpness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]

/-- Native peeling and guards, conditional on tariffs and lifting. -/
structure Alarm [HaveLevelContact] [PriorAPI] (R : Rates T.K) : Prop where
  light : Tariffs R → BlankLaw T → LampLaw R
  flare : TicketBook R → LiftLaw T → Flare R

/-- Assemble raw sharpness. -/
def AlarmAPI : Prop :=
  ∀ [HaveLevelContact] [PriorAPI]
    {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {R : Rates T.K}, T.EdgeCosts R → Alarm R

end OAI.NumberTheory.Langlands.BlochKato.TP
