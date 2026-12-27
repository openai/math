module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops.Portfolio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops.Assembly

/-!
# Existence of a portfolio of local paths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops

open P2 P2.Count Model

theorem exists_portfolio :
    ∃ t : Tariff, ∀ (σ : Scale) (F : Level) (S : Finset (FPlace F)),
      S.Nonempty → Nonempty (Portfolio t σ F S) := by
  exact assemble

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops
