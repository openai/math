module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowLinear

/-! Generic fibre functor on neutrals is linear. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

instance (W : Coh) (K : Type*) [Field K] [W.C.Linear K] [W.G.Linear K] [W.η.Linear K] :
    W.νη.Linear K where
  sca X _ a := Sheet.Map.Linear.sca X.widen (W.η.dom_all _) a

end OAI.NumberTheory.BSD.RADCOM.Coh
