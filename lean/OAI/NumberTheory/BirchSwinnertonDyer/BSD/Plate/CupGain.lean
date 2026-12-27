module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeRelative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.CupDia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BRelative

/-!
# Proofs for cup products on varieties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

open Dia ProdCat

private theorem gained {D E T : Dia (QP R)} (b : R →+* Qbar)
    (f : T ⟶ᵈ D.tensor E)
    (p : ((D.pt (arch b)).B ℚ).Pair ((E.pt (arch b)).B ℚ) ((T.pt (arch b)).B ℚ))
    (h : ∀ x y, (f.pt (arch b)).B ℚ (D.ptCup E (arch b) ℚ x y) = p x y) :
    (D.realize b).Pair (E.realize b) (T.realize b) p.overQ (seat b) :=
  (D.pair_seat_ptCup E b).post (f.hom_seat b) h

namespace QP

theorem pair_seat_cup' (X : QP R) (b : R →+* Qbar) :
    (X.realize b).Pair (X.realize b) (X.realize b)
      (bCup (X.pt (arch b)) ℚ).overQ (seat b) :=
  gained b ((ofHom (diag X)) ≫ᵈ (ofProd X X).inv) (bCup _ ℚ)
    (diag_cupAlong X (ptFunctor (arch b)) ℚ)

theorem Hom.pair_seat_relCup' {X Y : QP R} (j : Y ⟶ X) (b : R →+* Qbar) :
    (j.realizeRel b).Pair (X.realize b) (j.realizeRel b)
      (bRelCup (j.cont (arch b)) ℚ).overQ (seat b) :=
  gained b (pairDiag j) (bRelCup (j.cont (arch b)) ℚ)
    (pairDiag_cupAlong (ptFunctor (arch b)) j ℚ)

end QP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
