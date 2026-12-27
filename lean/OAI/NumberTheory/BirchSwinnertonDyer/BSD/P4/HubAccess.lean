module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HubImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Hub

/-! Accessor for hub implementation. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Ribbon

lemma hubDress_impl (X : Ribbon) (C : Context) (v k l) :
    X.hubDress C v k l = HubChoice.dress X C v k l := by
  rfl

end BSD.P4.Ribbon

namespace BSD.P4

lemma Pebble.hubDress {C : Context} (p : Pebble C) :
    p.X.hubDress C p.v p.k p.l = p.portrait := by
  rw [Ribbon.hubDress_impl]
  exact Ribbon.HubChoice.eq p

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
