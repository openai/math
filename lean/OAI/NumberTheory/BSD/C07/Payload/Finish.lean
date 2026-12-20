module

public import OAI.NumberTheory.BSD.C07.Payload.Defs
public import OAI.NumberTheory.BSD.C07.Payload.Raw
public import OAI.NumberTheory.BSD.AnalyticInput
public import OAI.NumberTheory.BSD.Central.Arith.Ext

public section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

class Finish [RFClosed] : Prop where
  finish {E : Geo} {a : ℕ} (ha : AnalyticInput E a)
    {S : ArithSys} [S.A.Dense] [S.A.Trimmed] (D : PayloadRaw S E) :
    ∃ (T : ArithSys) (G : PhaseGroup), T.A.Dense ∧ T.A.Trimmed ∧
      Nonempty (S.Ext T) ∧ Nonempty (Payload T E G)

end OAI.NumberTheory.BSD.C07
