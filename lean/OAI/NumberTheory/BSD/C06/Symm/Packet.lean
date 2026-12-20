module

public import OAI.NumberTheory.BSD.C06.Symm.SymPacket
public import OAI.NumberTheory.BSD.Central.Arith.Ext

@[expose] public section

open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD
namespace C06.Symm

/-- In one strong extension one can get systems with common
estimates on all arities, compatible with reindexing and with dummy append. -/
class API : Prop where
  get [RFClosed] (S : ArithSys) (E : Geo) (K : ℝ)
      (seed : ∀ n, ∃ X : PacketSys S E (Fin n), X.Valid .full 1 K) :
    ∃ T : ArithSys, Nonempty (S.Ext T) ∧ Nonempty (SymPacket T E K)

end C06.Symm
end OAI.NumberTheory.BSD
