module

public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C09.Vol.Model
public import OAI.NumberTheory.BSD.C09.Vol.Sound
public import OAI.NumberTheory.BSD.C09.Mask.Silks
public import OAI.NumberTheory.BSD.C09.Width.Compare
public import OAI.NumberTheory.BSD.C09.Derivative.Layer
public import OAI.NumberTheory.BSD.C09.Rigid.API

public section

namespace OAI.NumberTheory.BSD.C09.Width

class API : Prop where
  compare {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup} {T : Kernel A G} [T.Sound]
    {N : Numerics} (h : Model T N) :
    N.Compare
  layer {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup} {T : Kernel A G} [T.Sound]
    {N : Numerics} (h : Model T N) :
    Nonempty (Derivative.LayerModel N T.cost)
  tri {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup} {T : Kernel A G} [T.Sound]
    {N : Numerics} [N.Basic] [N.CenterLimit]
    (h : Model T N) (s : Silks T) :
    N.TriSlot

end OAI.NumberTheory.BSD.C09.Width
