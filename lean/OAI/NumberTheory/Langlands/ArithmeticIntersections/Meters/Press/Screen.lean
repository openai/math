module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Dividend

/-!
# Screened charts above the sky
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R]

namespace Press
open Patchwork Conservatory

variable {d : Press B} {p : Nat.Primes} {n : ℕ} {A : Row (d.L n).cat}

abbrev screen (d : Press B) (n) (i : d.c.Sky p) := (d.w n i).film
abbrev Frame (d : Press B) (p : Nat.Primes) {n : ℕ} (A : Row (d.L n).cat) :=
  ∀ i : d.c.Sky p, (d.screen n i).charts A

abbrev gross (x y : d.Frame p A) (i) :=
  (x i).strip.raw (aid _) (y i).strip

abbrev image (x : d.Frame p A) (i) := (d.k n i).map (x i)

abbrev sq (x y : d.Frame p A) (i) := dist (image x i) (image y i) ^ 2

/-- Raw cost read station by station. -/
def Ticket (x y : d.Frame p A) : Prop :=
  ∃ a : d.c.Fee p, ∀ i J s, gross x y i J s = a J s (i.rep s)

structure Screen (x y : d.Frame p A) : Prop where
  centered (i) : rk (image x i) = rk (image y i)
  ticket : Ticket x y
  back : Ticket y x

end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
