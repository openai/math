module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.AdicBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.ProofAdic

/-!
# Adic lattice properties
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

lemma FiniteType.adic {S : Dia TopCat.{0}} (h : S.FiniteType) (p : ℕ) [Fact p.Prime] :
    AdicFit S p := by
  exact fit h p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia
