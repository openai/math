module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Compensates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Fast
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spectral.SpectrumAPI
public import OAI.NumberTheory.Langlands.EdgeTower

/-!
# Packets on a tower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


open FundamentalCurve

class TowerPackets : Prop where
  exists_packets {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    ∃ P : Packets T.K,
      P.HasEnergy (Spectral.energy T.edgeMeasure) ∧ P.Fast ∧ P.Compensates

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
