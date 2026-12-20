module
public import OAI.NumberTheory.BSD.C09.Pivot.API
public import OAI.NumberTheory.BSD.C09.Derivative.API
public import OAI.NumberTheory.BSD.C09.Rigid.API
public import OAI.NumberTheory.BSD.C09.Vol.Model
public import OAI.NumberTheory.BSD.C09.Vol.Sound
public import OAI.NumberTheory.BSD.C09.Mask.Silks
public import OAI.NumberTheory.BSD.C03.Slope.Conv

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C09.Spread

class API : Prop where
  spread {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup} {T : Kernel A G} [T.Sound]
      {N : Numerics} [N.Basic] [N.Centered] [N.Varies] [N.Rigid]
      (h : Model T N) (s : Silks T) : N.Pivot ∧ N.Spread

end OAI.NumberTheory.BSD.C09.Spread
