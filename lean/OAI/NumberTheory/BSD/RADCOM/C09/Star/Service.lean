module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Masked
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Link
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Statement
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs

public section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver

class Service : Prop where
  exists_link {W : Coh} [W.Core] [W.Scaled] [W.Dense] [W.Trimmed] [W.Monster]
      {G : QGroup} (hG : G.Full)
      (R : Rotor W G) [R.Law] [R.HasTapes]
      {a : ℕ} (ha : 0 < a) (hb : Energy.PacketBound a R.price.cost) :
    ∃ (L : Weaver W G) (S : Sky G a), L.Link R S ∧ L.Masked ∧ S.Basic

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver
