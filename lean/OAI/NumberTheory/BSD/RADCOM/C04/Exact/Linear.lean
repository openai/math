module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Action
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Linear
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Tower
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowTargetLinear
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs

/-!
# Linearity of restriction-category action

The Linear instances on R and all vertex evaluations are automatic
from the rack instances, given a linear structure on C. Likewise for
`neutralV`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh) [W.Here] [Wide W.Neutral] [WideTensor W.Neutral]
    (P : GoodSet) [W.RRegular P]
    {K : Type*} [Field K] [W.C.Linear K]

instance : (W.ract P).forget.Linear K :=
  inferInstanceAs ((W.neutralV P 1).Linear K)

end OAI.NumberTheory.BSD.RADCOM.Coh
