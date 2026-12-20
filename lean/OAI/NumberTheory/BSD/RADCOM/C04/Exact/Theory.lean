module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Strong

public section
namespace OAI.NumberTheory.BSD.RADCOM

class RestrictionTheory : Prop extends RFTransport, Coh.RTheory where
  regular_here (W : Coh) [W.Here] [W.TorComplete] [W.Scaled] (P : GoodSet) :
    W.RRegular P

attribute [instance] RestrictionTheory.regular_here

end OAI.NumberTheory.BSD.RADCOM
