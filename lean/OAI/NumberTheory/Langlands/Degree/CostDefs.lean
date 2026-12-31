module

public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
public import OAI.NumberTheory.Langlands.ScoreLaw

/-! Height of a square-integrable flag. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

/-- Negative Lovász extension of a degree on the score cone. For neutral degrees
this is the height in total units. -/
def cost {L : Type*} [CompleteLattice L] [Ranked L] (D : Degree L) (x : Score2 L) : EReal :=
  -(D.lovasz x)

end OAI.NumberTheory.Langlands.Degree
