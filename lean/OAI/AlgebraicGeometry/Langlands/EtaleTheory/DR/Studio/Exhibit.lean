module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Deck
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Entree

/-! # Čech comparison isomorphism -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory Canvas

variable {K : Type} [Field K] {X : Spc} (u : X ⟶ spec K) {P : Family X}

lemma Studio.paint_bij [Entree] (d : Studio P) (I n) :
    Function.Bijective (paint u I d.cover n) :=
  ((forms I K).pull u).fromCech_bijective d.cover
    (fun _ w => Entree.affine I (X:=Over.mk (P.base w ≫ u)) (d.meet w)) n

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
