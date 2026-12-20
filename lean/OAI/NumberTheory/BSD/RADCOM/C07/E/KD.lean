module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.KD

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

class KDTheory : Prop where
  kd (W : Coh) [W.Here] [W.Scaled] [W.TorComplete] (P : GoodSet) : W.KD P

end OAI.NumberTheory.BSD.RADCOM.Coh
