module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Coffee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Brew.Brew

/-!
# Filling result
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic Probe P3 Vol Local Filling P3.Paired
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Parity _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{0}} [P.Saturated]
  {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair P.RAb ℤ} {A : PairedSlot p H}

variable {R : CochainComplex P.RAb ℤ}

/-- Obtain the filling and its shallow quotients. -/
theorem recipe (T : Plan r j A) (s : Well r j A R)
    (L : ∀ i, Subobject (R.X i)) (spring : Spring s L)
    (froth : Froth r A) (compact : ∀ i, PCompact p (s.M i : P.RAb))
    (large : 1001 ≤ r.Q) :
    Recipe T s L := by
  exact Brew.serve T L s spring froth compact large

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
