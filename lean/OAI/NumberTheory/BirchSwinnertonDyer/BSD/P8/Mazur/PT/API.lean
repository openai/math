module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Duet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.PT.Construct

/-!
# Poitou–Tate interface: existence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.PT

open Common Common.CRep _root_.CategoryTheory CategoryTheory Function P6.Length
open Nat (Primes)
open scoped P6.Patch
open P6.Patch (Tight)

variable {S : Finset Primes} {p : Primes}
variable {R : Type} [CommRing R] [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]
variable {M D : CRep R (GalS ℚ S)}

theorem available (hp : p ∈ S) (d : Duet p M D) : Nonempty (PT hp d) := by
  exact build hp d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.PT
