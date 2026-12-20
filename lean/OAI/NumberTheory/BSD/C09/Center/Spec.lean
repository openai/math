module

public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C09.Center.API
public import OAI.NumberTheory.BSD.C09.Mask.Silks
public import OAI.NumberTheory.BSD.C09.Vol.Model
public import OAI.NumberTheory.BSD.C09.Vol.Sound
public import OAI.NumberTheory.BSD.C09.Width.Compare

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C09.Center

class API : Prop where
  centered {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
    {T : Kernel A G} [T.Sound] {N : Numerics} [N.Basic] [N.Compare]
    (h : Model T N) (s : Silks T) : N.Centered

end OAI.NumberTheory.BSD.C09.Center
