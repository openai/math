module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cabin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.InflateSing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP

/-!
Singleton versions of the Galois formulas in Cabin.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

open Mesh Sing

variable (X : QP ℚ) (ℓ : Nat.Primes) (g : GalAbs ℚ)

theorem inflate_cordQ_gal (x) :
    inflate (X.pt (arch (placeQ ()))) ℚ_[ℓ.val] (X.cordQ.gal ℓ g x) =
      X.gact (placeQ ()) ℚ_[ℓ.val] g (inflate _ _ x) :=
  (Dia.of X).inflate_cordQ_gal ℓ g x

theorem inflateN_cordNQ_gal (n x) :
    inflateN (X.pt (arch (placeQ ()))) ℚ_[ℓ.val] n ((X.cordNQ n).gal ℓ g x) =
      (X.gact (placeQ ()) ℚ_[ℓ.val] g).slice n (inflateN _ _ n x) :=
  (Dia.of X).inflateN_cordNQ_gal ℓ g n x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
