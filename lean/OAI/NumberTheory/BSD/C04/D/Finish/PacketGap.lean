module

public import OAI.NumberTheory.BSD.C04.Assembly.Output
public import OAI.NumberTheory.BSD.C04.Milestone

public section

namespace OAI.NumberTheory.BSD.C04
open RankCircuits.EC

class PacketFinishGap [RFClosed] : Prop where
  run (S : ArithSys) (E : Geo) (C : ℝ) (hc : 0 ≤ C) (T : AgeError.Output) :
    (∀ g : ℕ, Nonempty (Assembled S E C T (Fin g))) → Rich S E

end OAI.NumberTheory.BSD.C04
