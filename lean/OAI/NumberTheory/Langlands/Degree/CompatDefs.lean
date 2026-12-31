module

public import OAI.NumberTheory.Langlands.Degree.HN2
public import OAI.NumberTheory.Langlands.DegreeAlgebra
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs

/-!
# Compatibility of degrees (P2)

At finite energy, equivalent to a lower bound on synergy of energies
under test charges. See also P9 surplus for general concave functions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Proximal step associated to the Lovász extension of D. -/
def prox (D : Degree L) (F : Score2 L) : Score2 L :=
  (D + F.degree).hn2

/-- The step of D improves E by at least c. -/
def Compat (D E : Degree L) (c : ℝ) : Prop :=
  ∀ F : Score2 L, E.lovasz F + (c : EReal) ≤ E.lovasz (D.prox F)

end OAI.NumberTheory.Langlands.Degree
