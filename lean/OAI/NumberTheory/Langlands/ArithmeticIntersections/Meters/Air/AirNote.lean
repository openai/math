module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PacketAPI

/-!
# Waves on digit rows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set
open scoped NNReal
open Measurements Digit

structure Note (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] (Z : Type) (r : Range) where
  k : ℕ
  row : Z → DA p D →ₗ[AinfC p] DA p (ZMod (p^k))
  w : Wave r

def Range.start (r : Range) := -log r.hi
def Range.Octave (r : Range) (p : ℕ) := r.hi = p*r.lo

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
variable {Z : Type} {r : Range}

@[implicit_reducible]
def Note.atPoint (x : Note p D Z r) (z : Z) : Digit.Row p D :=
  ⟨x.k, x.row z, fun u => x.w.h (exp (-u))⟩

def packet (xs : List (Note p D Z r)) (z : Z) : DigitPacket p D :=
  ⟨r.start, r.base, xs.map (·.atPoint z)⟩

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
