module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Venue

/-!
# Navigation to each evaluation of a measured prime
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Node
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {d : Press B}

variable {b : Booth d E}

namespace Venue

variable (v : Venue b)

abbrev hall (p : Nat.Primes) := v.home.prime p

/-- Browser aimed at a particular evaluation after realization. -/
abbrev Reader (p : E) (e : (v.hall p).Eval) :=
  b.W.Browser p (v.sol.loc p) (v.hall p).sections e

structure Tour where
  read (p : E) (e : (v.hall p).Eval) : v.Reader p e

abbrev image (A : Row B.R.Bs) := v.m.bundleR.row A.asB

/-- Browser index. -/
abbrev _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Step (d : Press B) {E} (p : ↥(E : Finset Nat.Primes)) :=
  (d.raw E).Ix p

end Venue
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
