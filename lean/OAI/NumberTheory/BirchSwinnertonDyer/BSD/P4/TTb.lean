module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Ctrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Inflate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Log

/-- Controlled twists on a coefficient plot, including legs when light. -/
abbrev TTb {α : Type} (b : Budget α) (I : Type) :=
  LegTwist I (Ctrl b.u Pole) (Ctrl b.u Seam) (ClosedLeg b)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
