module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.MVI.MVInduction
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.DFlag
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Across
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FMV

/-! # Two inputs promised by the Zariski cohomology theory -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG MVI

class Entree : Prop where
  affine {K : Type} [Field K] (I) {X : Over (spec K)} :
    IsAffine X.left → (aug I X).f.QI
  binary {K : Type} [Field K] (I) {X A B C : Over (spec K)}
    {a : A ⟶ X} {b : B ⟶ X} {c : C ⟶ A} {d : C ⟶ B} :
    Binary a b c d → Cx.Split (pullChain I a).f (pullChain I b).f
      (pullChain I c).f (pullChain I d).f

variable {K : Type} [Field K] {X A B C : Over (spec K)}

lemma tailMap_move (p) (a : A ⟶ X) (i x) :
    ((move a).fil p).f i ((tailMap X p).f i x) =
      (tailMap A p).f i ((pullChain (tail p) a).f.f i x) :=
  Subtype.ext (pull_downT (full_tail p) a x)

lemma mv [Entree] {a : A ⟶ X} {b : B ⟶ X} {c : C ⟶ A} {d : C ⟶ B}
    (h : Binary a b c d) : FCx.MV (move a) (move b) (move c) (move d) :=
  fun p i => (Entree.binary _ h i).transfer (tailMap_move p a i) (tailMap_move p b i)
    (tailMap_move p c i) (tailMap_move p d i)
    (tailMap_bij ..) (tailMap_bij ..) (tailMap_bij ..) (tailMap_bij ..)

lemma empty (I) (h : IsEmpty X.left.Pt) (i) :
    Subsingleton ((chain I X).term i) := by
  obtain ⟨D⟩ := ((forms I K).pull X.hom).discontinuous_derived zariski i
  exact ⟨fun x y => (D.bij (zariski.id X.left)).1 (a₁:=x) (a₂:=y) (by
    funext p
    have t : spec p.probe ⟶ X.left := p.x
    exact (h.false (Space.ptMap t ((Space.ptSpec _).symm ⊥))).elim)⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
