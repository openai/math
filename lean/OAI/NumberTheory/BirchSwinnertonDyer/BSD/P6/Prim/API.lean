module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Origin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Singular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Mast.Gaussian


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common NumberField Orbit Sieve
open scoped West

variable {p : Nat.Primes} {u : Gauss ℤ}

theorem ray_balances (hu : Quarter p u) (hp : p.val ≠ 2)
    {b : GLabel p} (hb : Anchors p b) :
    Balances p (spin hp).symm gIU b (rayOrigin hu hp) := by
  exact Mast.ray_balances hu hp hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
