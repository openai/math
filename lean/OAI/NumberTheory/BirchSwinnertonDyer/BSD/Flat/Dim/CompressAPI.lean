module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Impl

/-!
Non-catalytic compression interface.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

open Filter

theorem exists_noncat {k : ℕ} (step : Step k) :
    ∃ a : ℚ, 0 < a ∧ a < 1/100000 ∧
    ∀ s c : ℕ, 1 ≤ c → ∀ᶠ n in large, (Params.mk k a s c n).Noncat := by
  exact Compress.conclude step

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
