module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ReadMatrices
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.WardMist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.WardMist

/-!
# Defining equation for use within the leg implementation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber

open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context} {W : WX C}
variable {ps : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ}

lemma mist_eq (h : W.Chamber ps x a b τ) (p : Nat.Primes) :
    h.mist p = h.drizzle p := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber
