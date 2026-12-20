module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Ready
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Input

public section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

class CollisionThm [EvalTheory] : Prop where
  collision {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
      {R : Rotation (W.evalBase S) G} (h : F.Ready R) :
    C09.Energy.CollisionLaw R F.h (fun B => F.charge B 0)

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
