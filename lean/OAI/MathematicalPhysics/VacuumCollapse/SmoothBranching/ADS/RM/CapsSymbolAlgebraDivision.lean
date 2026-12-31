module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralDefs

/-!
# Division about a frequency

Subtract from a symbol its value at a given frequency, and divide by the
frequency vector minus that point. The coefficients are written as sums of
two symbols, of orders that allow for both the growth of the original symbol
and the size of the subtracted term. We state this for torus symbols and
the parabolically weighted `LapSymbol`. The coefficients are not canonical.

This tool is used to determine the principal symbol (including when
transferring an operator across intersecting charts): the decomposition
gives exact factorizations with constant-coefficient differential operators.
Such smooth PDO calculus is background to ADS, for example.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section

open Ultra Micro

class SymbolDivision : Prop where
  tor {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (PS n → E)}
      (ha : TorSymbol b A m a) (p : Hy (V n)) :
    ∃ g h : Hy (Fin n → PS n → E),
      (∀ i : Fin n, TorSymbol b (A / brk p) m (g i)) ∧
      (∀ i : Fin n, TorSymbol b (A * brk p ^ (m - 1)) 0 (h i)) ∧
      Ev (∀ z, a z - a (z.1, p) = ∑ i, (z.2 i - p i) • (g i z + h i z))

  lap {b : Budget} {A : Hy ℝ} {m : ℝ} {f : Hy (ℝ → ℝ → ℂ)}
      (hf : LapSymbol b A m f) (t₀ z₀ : Hy ℝ) :
    ∃ gt gz ht hz : Hy (ℝ → ℝ → ℂ),
      LapSymbol b (A / lapSize t₀ z₀) m gt ∧
      LapSymbol b (A / lapSize t₀ z₀ ^ 2) m gz ∧
      LapSymbol b (A * lapSize t₀ z₀ ^ (m - 1)) 0 ht ∧
      LapSymbol b (A * lapSize t₀ z₀ ^ (m - 2)) 0 hz ∧
      Ev (∀ t z, f t z - f t₀ z₀ =
        (t - t₀) • (gt t z + ht t z) + (z - z₀) • (gz t z + hz t z))

alias TorSymbol.divide := SymbolDivision.tor
alias LapSymbol.divide := SymbolDivision.lap

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
