module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilDefs

/-!
# Radical local parameters
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

/-- The parameters are chosen by extracting indicated roots of the local
functions `x/y-a` or `y/x`. This convenient normalization suffices for all
applications (vanishing orders do not depend on the choice of parameters).
It also forces all formal expansions to be algebraic series. -/
def Radical (P : Pencil) : Prop :=
  ∀ p, ∃ e : ℕ, 0 < e ∧
    ((P.tY p = 1 ∧ ∃ a, P.tX p = PowerSeries.C a + PowerSeries.X ^ e) ∨
     (P.tX p = 1 ∧ P.tY p = PowerSeries.X ^ e))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
