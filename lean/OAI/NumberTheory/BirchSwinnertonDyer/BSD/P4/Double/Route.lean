module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Step
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.RoundTrip

/-!
# Arbitrary change of pool
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double
open _root_.CategoryTheory CategoryTheory Log Pack

variable {C : Context} (V : Primary) {I : Type} (A B : I → Pool C)

lemma route :
    ∃ f : ∀ i, ((A i).D V).rational ⟶ ((B i).D V).rational,
      C.R.W.plotAQ.Shows (.basic 0)
        (fun i => C.R.paletteAQ.live ((A i).supp ∪ (B i).supp)) f ∧
      ∀ i, Step V (A i) (B i) (f i) := by
  exact step_all V A B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double
