module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Attach

/-!
# External cup products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

namespace Dia

variable (D E : Dia (QP R)) (b : R →+* Qbar)

theorem pair_seat_ptCup :
    (D.realize b).Pair (E.realize b) ((D.tensor E).realize b)
      (D.ptCup E (arch b) ℚ).overQ (seat b) := by
  exact D.attachPair E b

theorem pair_seat_ptCup_slice (i j k : ℤ) (h : i+j=k) :
    (D.realizeN b i).Pair (E.realizeN b j) ((D.tensor E).realizeN b k)
      ((D.ptCup E (arch b) ℚ).sliceProdQ i j k h) (seat b) :=
  (D.pair_seat_ptCup E b).sliceProdQ (D.graded_realize b) (E.graded_realize b)
    ((D.tensor E).graded_realize b) i j k h

end Dia

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
