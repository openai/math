module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Top
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble.Finish

/-!
Catalytic tag elimination under `Step k`. For each rational a strictly
between 0 and 1, there is one positive saving d that works for all s and c
once n is sufficiently large along the factorials.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly

open Filter

public theorem eventually_elim (k : ℕ) (h : Step k) (a : ℚ) (ha : 0 < a)
    (ha' : a < 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in large, ∀ s c, Elim ⟨k,a,s,c,n⟩ d := by
  exact Assemble.catalytic k h a ha ha'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly
