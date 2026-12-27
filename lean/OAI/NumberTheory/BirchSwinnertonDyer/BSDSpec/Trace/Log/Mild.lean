module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Continuation

/-!
# Euler logarithm from mild estimates
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log

open Sums

variable {ι : Type} {q : ι → ℕ} {Λ Λ' : ι → Multiset ℂ} {α : ℝ}

lemma ratio_mild (g : GoodQ q) (ha : 0 ≤ α) (h : Valid q Λ α) (h' : Valid q Λ' α)
    (hd : Mild (coeffs q Λ Λ') α) :
    ∃ f, IsLog (factors q Λ / factors q Λ') α f := by
  let := g.base; have _ := ha; exact ⟨_, ratio_isLog g h h' hd⟩

lemma single_mild (g : GoodQ q) (ha : 0 ≤ α) (h : Valid q Λ α)
    (hd : Mild (aggregate q fun v ↦ (Λ v).sum) α) :
    ∃ f, IsLog (factors q Λ) α f := by
  simpa using ratio_mild g ha h Valid.zero (by simpa using hd)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log
