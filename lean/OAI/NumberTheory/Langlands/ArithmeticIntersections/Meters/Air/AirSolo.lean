module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Solo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirKernel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirWave

/-!
# F Digit atom is exactly the positive raw digit image
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set MeasureTheory Filter
open scoped Topology
open Measurements Digit

variable {p : Nat.Primes} {D : ALab finiteKit}
variable {Z : Type} {r : Range}
variable (xs : List (Note p D Z r)) (z : Z)

variable [PPower p D] [PeriodAPI]

lemma stony : Stony (lattice xs z) := by
  obtain ⟨B,h⟩ := between xs
  exact ⟨shell xs z,max B 0,le_max_right ..,(h z).mono le_rfl (le_max_left ..)⟩

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C Floor} [L.Law]
variable [VerticalSystem] {N : Type} [Nontrivial N] [PacketAPI] [Digit.RowAPI]
variable {e : Epoch p N} {w : Stand L e} {k : w.film.price.Recovery}

theorem solo (sc : w.Scans k) (P : Spool) (hr : r.Octave p) :
    (P.solo w k).read D (lattice xs z) = receive xs P w k z := by
  apply P.solo_show sc D (stony xs z)
  rw [(periodic xs z).rescale, show octSlide 0 (lattice xs z) = lattice xs z by
    funext u; simp [octSlide]]
  exact etch xs e hr z

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
