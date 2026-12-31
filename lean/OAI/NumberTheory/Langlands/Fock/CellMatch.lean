module

public import OAI.NumberTheory.Langlands.Fock.Chart
public import OAI.NumberTheory.Langlands.DG.CellAssoc

/-! Agreement between comparison cells and generator data. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open _root_.CategoryTheory DG
variable {E : Ac.{0}} {A : DGCat.{0}} {j : E ⥤ A.Obj}

structure BrMatches {m n} (P : Weft j m) (Q : Weft j n)
    (β : ∀ x y, IsoA (m x y) (n y x)) (d : Cell2 A A A) : Prop where
  valid : BrCell P.prod Q.prod d
  plots : P.BraidPlots Q β d.point

structure AssMatches {m n l k} (P : Weft j m) (Q : Weft j n)
    (R : Weft j l) (S : Weft j k)
    (α : ∀ x y z, IsoA (n (m x y) z) (k x (l y z))) (d : Cell3 A A A A) : Prop where
  valid : AssCell P.prod Q.prod R.prod S.prod d
  plots : P.AssocPlots Q R S α d.point

end OAI.NumberTheory.Langlands.Fock
