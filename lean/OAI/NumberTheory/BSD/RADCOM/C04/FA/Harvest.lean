module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Pace
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Ripe
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay
public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Hamper

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

/-- Second-side ingredients for one curve. -/
structure Orchard (V : Coh) [V.Zonal] (P : GoodSet) (E : Curve) where
  T : Tariff E
  valid : T.Valid
  good {p} : p ∈ P → E.PGood p
  U : Ultrafilter Plan
  pace : Pace P U
  B : Plan → Bay
  D : ∀ i, Diagram E (B i).L
  ripe (i) : (D i).Ripe i.t (B i).cost (B i).δ T
  R : Relay U B V

class Harvest : Prop where
  harvest {V : Coh} [V.Zonal] [V.FormComplete] [V.TorComplete] [V.Scaled]
    {P : GoodSet} [V.RRegular P] {E : Curve} (o : Orchard V P E) :
    ∃ H : Recovery.Hamper V P E, H.Family o.T.C

end OAI.NumberTheory.BSD.RADCOM.C04.FA
