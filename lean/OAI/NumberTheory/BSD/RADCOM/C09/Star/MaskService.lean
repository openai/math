module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Service

/-! # Masks, prior to second-generation kernels -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver

class MaskService : Prop where
  masks {W : Coh} [W.Core] [W.Scaled] [W.Dense] [W.Trimmed] [W.Monster]
      {G : QGroup} (hG : G.Full)
      (R : Rotor W G) [R.Law] [R.HasTapes]
      {a : ℕ} (ha : 0 < a) (hb : Energy.PacketBound a R.price.cost) :
    ∃ (L : Weaver W G), (∀ w, (L.base w).Normal R) ∧
      L.Normal R ∧ L.Ready ∧ L.Masked

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver
