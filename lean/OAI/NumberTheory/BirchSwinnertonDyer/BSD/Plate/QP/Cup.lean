module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeRelative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CupGain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge

/-!
# Cup products, Hodge bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

namespace QP

theorem pair_seat_cup (X : QP R) (b : R →+* Qbar) :
    (X.realize b).Pair (X.realize b) (X.realize b)
      (bCup (X.pt (arch b)) ℚ).overQ (seat b) := by
  exact X.pair_seat_cup' b

theorem Hom.pair_seat_relCup {X Y : QP R} (j : Y ⟶ X) (b : R →+* Qbar) :
    (j.realizeRel b).Pair (X.realize b) (j.realizeRel b)
      (bRelCup (j.cont (arch b)) ℚ).overQ (seat b) := by
  exact j.pair_seat_relCup' b

theorem pair_seat_cup_slice (X : QP R) (b : R →+* Qbar)
    (i j k) (h : i+j=k) :
    (X.realizeN b i).Pair (X.realizeN b j) (X.realizeN b k)
      ((bCup (X.pt (arch b)) ℚ).sliceProdQ i j k h) (seat b) :=
  (X.pair_seat_cup b).sliceProdQ (X.graded_realize b) (X.graded_realize b)
    (X.graded_realize b) i j k h

theorem Hom.pair_seat_relCup_slice {X Y : QP R} (u : Y ⟶ X) (b : R →+* Qbar)
    (i j k) (h : i+j=k) :
    (u.realizeRelN b i).Pair (X.realizeN b j) (u.realizeRelN b k)
      ((bRelCup (u.cont (arch b)) ℚ).sliceProdQ i j k h) (seat b) :=
  (u.pair_seat_relCup b).sliceProdQ (u.graded_realizeRel b) (X.graded_realize b)
    (u.graded_realizeRel b) i j k h

theorem realizeN_f_eq_bot (X : QP R) (b : R →+* Qbar)
    {n i : ℤ} (h : n < i) : (X.realizeN b n).F i = ⊥ := by
  exact Estimates.f_bot X b h

theorem realizeN_f_zero (X : QP R) (b : R →+* Qbar)
    (n : ℤ) : (X.realizeN b n).F 0 = ⊤ := by
  exact Estimates.f_zero X b n

theorem realizeN_w_eq_bot (X : QP R) (b : R →+* Qbar)
    {n i : ℤ} (h : i < n) : (X.realizeN b n).H.W i = ⊥ := by
  exact Estimates.w_bot X b h

theorem realizeN_w_le (X : QP R) (b : R →+* Qbar)
    (n : ℤ) : (X.realizeN b n).H.W (2*n) = ⊤ := by
  exact Estimates.w_le X b n

theorem realizeN_isPure (X : QP R) (b : R →+* Qbar)
    (n : ℤ) (h : X.Proj) : (X.realizeN b n).H.IsPure n := by
  exact Estimates.pure X b n h

end QP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
