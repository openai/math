module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Taylor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Total
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation.Fricke
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Records


set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell

namespace Equation

theorem abacus :
    ∃ N : Coefficients → ℕ, FP.R N ∧ (∀ w, 0 < N w ↔ Valid w) ∧
      ∀ w, Valid w → ∃ P, BSDSpec.Taylor.Records (curve w) P ∧ P.N = N w := by
  exact ⟨level, level_R, level_valid, fun w h => by
    let := h.1
    exact ⟨_, Taylor.records (curve w), by rw [level, _root_.dite_eq_left h]; rfl⟩⟩

theorem abacus_count :
    ∃ c : Coefficients × ℕ → ℕ, FP.R c ∧
      ∀ w (p : Nat.Primes), c (w,p) = BSDSpec.Taylor.Page.count (model w) p := by
  exact count_total

end Equation

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell
