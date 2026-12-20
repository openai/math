module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Service

/-! # Volume and second-generation kernels from fixed tapes -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver

class BaseService : Prop where
  base {W : Coh} [W.Core] [W.Scaled] [W.Dense] [W.Trimmed] [W.Monster]
      {G : QGroup} (hG : G.Full)
      (R : Rotor W G) [R.Law] [R.HasTapes]
      {a : ℕ} (ha : 0 < a) (hb : Energy.PacketBound a R.price.cost)
      (L : Weaver W G) (hbase : ∀ w, (L.base w).Normal R)
      (hn : L.Normal R) (hr : L.Ready) :
    ∃ z, ∃ (S : Sky G a), Link {L with second := z} R S ∧ S.Basic

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver
