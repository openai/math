module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Strong
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Linear

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong

variable [RFTransport] {W V : Coh} [W.Here] [V.Here]
    (F : W.Strong V) [F.Here] (P : GoodSet) [W.RRegular P] [V.RRegular P]
    {K : Type*} [Field K] [W.C.Linear K] [V.C.Linear K]

instance [F.c.Linear K] : (F.rf P).Linear K := by unfold rf; infer_instance

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong
