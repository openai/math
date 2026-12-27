module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeftImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
variable {C : Context} {W : WX C} {L M : W.Limb}
variable {x : W.α → Wrd L.I} {y : W.α → Wrd M.I} {z : W.α → Wrd W.I}

lemma stack_eq (w : Weft L M x y z) (g : Glass C.R) :
    w.stack g = w.stackImpl g := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
