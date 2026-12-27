module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TLift.LiftImpl

/-!
# Lifting geometric tensors

For integral Betti tensors in the word algebra,
being Galois-fixed over a finite extension can be tested
in one arbitrarily chosen ℓ-adic realization.
The resulting orbit is a **common integral** system across primes.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

theorem global_tensor {L N : Type}
    (X : WW L) (Y : WW N) (p : Nat.Primes)
    (t : Matrix Y.ι X.ι ℤ)
    (h : ∀ᶠ g in 𝓝 (1 : GalAbs ℚ),
      Y.coeff.act p g * t.castInt ℤ_[p] = t.castInt ℤ_[p] * X.coeff.act p g) :
    ∃ f : Coeff.GeoMap X.coeff Y.coeff, f.matrix = t := by
  exact TLift.global X Y t p h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW
