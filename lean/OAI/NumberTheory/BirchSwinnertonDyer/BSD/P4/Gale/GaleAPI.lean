module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaleRow

/-! # Transport formula in de Rham jet coordinates -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gale
open Filter Module P2 SharedCat

/-- Row transport on thick seams, after multiplying by p^k.
See `WindRows`. Uniform exponent as sensor, fees,
slots and integral representatives vary. -/
lemma thickWindRows (A : Primary) {x y : Gale} {E : Cut Seam}
    (hc : E.val.Compact) (hf : Forward E x.c y.c)
    (ht : Thick x y E) {p : Nat.Primes} (l : Dual ℚ_[p] (A.dR p)) :
    ∀ᶠ k in atTop, WindRows A x y E l k := by
  exact Impl.thickWindRows A hc hf ht l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gale
