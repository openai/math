module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Land
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtCup

/-!
# Rational Betti cups

External product `D.bqCross E` for diagrams.
Internal product `X.bqCup` for varieties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory

variable {D E D' E' : Dia (QP ℚ)} {i j : ℤ} {X Y : QP ℚ}

namespace Dia

/-- External Betti cup. -/
abbrev bqCross (D E : Dia (QP ℚ)) :
    DG.Pair D.BQ E.BQ (D.tensor E).BQ :=
  D.ptCup E archQ ℚ

lemma bqCross_bilinear (D E : Dia (QP ℚ)) : (D.bqCross E).Bilinear ℚ :=
  D.ptCup_bilinear ..

lemma tensorDeg_bqCross (f : D.Hom D' i) (g : E.Hom E' j) (x y) :
    (f.tensorDeg g).BQ (D'.bqCross E' x y) =
      D.bqCross E (f.BQ (D'.BQ.par j x)) (g.BQ y) :=
  tensorDeg_cupAlong ..

lemma tensor_bqCross (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') (x y) :
    (f.tensor g).BQ (D'.bqCross E' x y) = D.bqCross E (f.BQ x) (g.BQ y) :=
  tensor_cupAlong ..

lemma tensorRight_bqCross (f : D.Hom D' i) (E) (x y) :
    (f.tensorRight E).BQ (D'.bqCross E x y) = D.bqCross E (f.BQ x) y :=
  tensorRight_cupAlong ..

lemma tensorLeft_bqCross (D) (g : E.Hom E' j) (x y) :
    (g.tensorLeft D).BQ (D.bqCross E' x y) = D.bqCross E (D.BQ.par j x) (g.BQ y) :=
  tensorLeft_cupAlong ..

lemma pr₁_bq (D : Dia (QP ℚ)) (X) (x) :
    (pr₁ D X).BQ x = D.bqCross (of X) x X.bqOne :=
  (cupAlong_bOne ..).symm

lemma pr₂_bq (X) (D : Dia (QP ℚ)) (x) :
    (pr₂ X D).BQ x = (of X).bqCross D X.bqOne x :=
  (bOne_cupAlong ..).symm

end Dia

namespace QP

/-- Internal product on rational Betti. -/
abbrev bqCup (X : QP ℚ) : DG.Pair X.BQ X.BQ X.BQ :=
  Sing.bCup (X.pt archQ) ℚ

lemma self_graph_bqCross (X : QP ℚ) (x y) :
    (Dia.Land.self X).graph.BQ ((Dia.of X).bqCross (Dia.of X) x y) = X.bqCup x y := by
  rw [Dia.Land.self_graph_eq]
  exact Dia.diag_cupAlong ..

lemma bqCup_bilinear (X : QP ℚ) : X.bqCup.Bilinear ℚ :=
  Sing.bCup_bilinear (X.pt archQ) ℚ

lemma bqCup_assoc (X : QP ℚ) (x y z) :
    X.bqCup (X.bqCup x y) z = X.bqCup x (X.bqCup y z) :=
  Sing.bCup_assoc (X := X.pt archQ) x y z

lemma Hom.BQ_bqCup (u : X ⟶ Y) (x y) :
    u.BQ (Y.bqCup x y) = X.bqCup (u.BQ x) (u.BQ y) :=
  Sing.bPull_bCup (u.pt archQ).hom.continuous x y

lemma bqOne_bqCup (X : QP ℚ) (x) : X.bqCup X.bqOne x = x :=
  Sing.bOne_bCup (X := X.pt archQ) x

lemma bqCup_bqOne (X : QP ℚ) (x) : X.bqCup x X.bqOne = x :=
  Sing.bCup_bOne (X := X.pt archQ) x

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
