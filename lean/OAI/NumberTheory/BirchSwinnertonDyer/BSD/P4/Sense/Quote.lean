module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Quotation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ControlVector
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Mean

/-! Mean Euler length: theorem. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Fintype I] [LinearOrder I] (S : Sense R p I)

/-- Length of the unit gives the normalization for every word.
The finite-length domain should be extension-closed; in particular
this applies to lengths with values in `ENNReal`. -/
theorem quoted (L : LocalLen (Obj S.P)) [L.ok.IsClosedUnderExtensions]
    (hu : L.ok ((reps _).obj (vunit S.P))) {d : ℝ}
    (he : L.len ((reps _).obj (vunit S.P)) = d) (x : Wrd I) :
    S.Quoted L d x := by
  exact S.quote_all L hu he x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
