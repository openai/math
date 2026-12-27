module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Z
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Cyclo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR

/-!
The universal Soulé cocycle and its specialization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Soule

open Filter
open Nat (Primes)

variable {R : Type} [CommRing R] {p : Primes}

/-- Conductor. -/
def modulus (d : Bool) : ℕ := if d then 4 else 1

/-- Order of roots used (no auxiliary primes). -/
def tower (p : Primes) (d : Bool) (n : ℕ) : ℕ :=
  p.val ^ n * modulus d

/-- Order of roots used in general. -/
def height (p : Primes) (d : Bool) (m : Finset Primes) (n : ℕ) : ℕ :=
  tower p d n * ∏ q ∈ m, q.val

/-- Finite level sum. -/
def packet (i : ℤ_[p] →+* R) (η : ΓQ →* R) (N : ℕ) (g : ΓQ) : R :=
  ∑ ζ ∈ level N, η (label N ζ) * i (kum p g ζ)

/-- Cyclotomic Kummer moment at a coefficient character.
For convenience we write an ultralimit; for admissible
characters into Tight rings this is a true limit as we'll see. -/
def moment [TopologicalSpace R] (i : ℤ_[p] →+* R) (η : ΓQ →* R)
    (d : Bool) (m : Finset Primes) (g : ΓQ) : R :=
  (Ultrafilter.map (fun n => packet i η (height p d m n) g) (Ultrafilter.of atTop)).lim

/-- Twist by the sign character. -/
def withSign (d : Bool) (η : ΓQ →* R) : ΓQ →* R :=
  η * ((Int.castRingHom _).toMonoidHom.comp (Split.χ d))

end BSD.P6.Soule

namespace BSD.P6.Split

open Common Common.Hodge Brand Patch Soule
open scoped PowerSeries.WithPiTopology

/-- Universal cocycle (on a branch). -/
def Z {p : Nat.Primes} (d : Bool) (i : Branch p) (g : Γ) (_ : Unit) : Λ p :=
  moment (algebraMap ℤ_[p] _) (withSign d (wind i)) d ∅ g

/-- Cocycle value at weight `-t`. -/
def w (p : Nat.Primes) (d : Bool) (t : ℕ) (g : Γ) : ℤ_[p] :=
  weight p (-t) (Z d (-t) g ())

/-- Period for the sign twist. -/
def ramp (p : Nat.Primes) (d : Bool) : BDR p :=
  if d then -algebraMap (PadicAlgCl p) _ ((ratPlace p).prolong iQbar) else 1

end BSD.P6.Split

end OAI.NumberTheory.BirchSwinnertonDyer
