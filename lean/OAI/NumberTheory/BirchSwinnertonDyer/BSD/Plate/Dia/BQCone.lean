module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes

/-!
# Rational Betti cone sequences
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

variable {X Y Z : Dia (QP ℚ)}

lemma ConeView.lesBQ {u : X ⟶ᵈ Y} (b : ConeView u Z) :
    DG.LES u.BQ b.π.BQ b.ι.BQ :=
  b.les ((Sing ℚ).pre (QP.ptFunctor archQ))

lemma Hom.lesBQ (u : X ⟶ᵈ Y) :
    DG.LES u.BQ u.π.BQ u.ι.BQ :=
  u.view.lesBQ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia
