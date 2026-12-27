module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Kummer

/-!
The specialized leading Kummer cochain.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split

open Common Brand Soule

def z {p : Nat.Primes} (i : Branch p) (g : GalAbs ℚ) : ℤ_[p] :=
  ∑ ζ ∈ level (N p (tint i)), θ i (label (N p (tint i)) ζ) * kum p g ζ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
