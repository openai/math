module

public import OAI.NumberTheory.Langlands.EdgeTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.Wave
public import OAI.NumberTheory.Langlands.FiniteContactTail.FiniteTail
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

open FundamentalCurve

/-- Every valid arithmetic tower has rates, for any assignment of
contacts with correct weighted sum and good finite-place tails
(in particular the canonical contact laws). -/
class HaveEdgeCosts : Prop where
  costs {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] [Stabilizers T.K] [HasContact T.K]
    [WaveContact T.K] [FiniteContactTail T.K] :
    T.EdgeCosts T.rates

end OAI.NumberTheory.Langlands.BlochKato.TP
