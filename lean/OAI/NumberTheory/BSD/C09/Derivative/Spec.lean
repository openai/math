module

public import OAI.NumberTheory.BSD.C09.Derivative.API
public import OAI.NumberTheory.BSD.C09.Derivative.Layer
public import OAI.NumberTheory.BSD.C07.Haar.Pin
public import OAI.NumberTheory.BSD.C09.Energy.Def

@[expose] public section

namespace OAI.NumberTheory.BSD.C09.Derivative

class API : Prop where
  varies (N : Numerics) [N.Basic] [N.Centered]
    {G : PhaseGroup} (hG : G.Standard)
    (C : Cost G) (hC : C.Good)
    (hReg : ∀ P : WaveSum, C.Regular (P.profile G))
    (hE : C.WaveBound N.a N.C)
    (L : LayerModel N C) : N.Varies

end OAI.NumberTheory.BSD.C09.Derivative
