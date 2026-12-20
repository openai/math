module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
public import OAI.NumberTheory.BSD.RADCOM.C11.Word.Equiv
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Grid

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Word

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {α Λ : Type}

structure Grid.Integral (g : Grid W α Λ) (d : Chart W.columnShell ℝ) : Prop where
  B (f) : d.Integral W.oneCol W.oneCol (g.B f).arr
  σ (a) : d.Integral W.oneCol W.oneCol (g.σ a).arr

variable [C.Tensor]

structure WordGrid (W : C.Ob) (α Λ : Type) where
  letter : Grid W α Λ
  word (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Grid (W.word I) (I × α) (I → Λ)

namespace WordGrid
variable (g : WordGrid W α Λ)

structure Valid : Prop where
  unary : (g.word Unit).Reindex g.letter (unaryCoord α) (unaryLabel Λ) W.id
  rename {I J : Type}
      [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J] (e : J ≃ I) :
    (g.word I).Reindex (g.word J) (renameCoord e α) (renameLabel e Λ) (W.wordRename e).inv
  split {I J K : Type}
      [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J]
      [Fintype K] [DecidableEq K] [Nonempty K] (e : J ⊕ K ≃ I) :
    (g.word I).IsProd (g.word J) (g.word K)
      (splitCoord e α) (splitLabel e Λ) (W.wordSplit e).inv

structure Integral {U : Type} (d : Words W U) : Prop where
  letter (x : U) : g.letter.Integral (d.letter x)
  word {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (x : I → U) :
    (g.word I).Integral (d.chart x)

end WordGrid

def GridRich (C : Sheet) [C.Linear KB] [C.Tensor] [C.Length] : Prop :=
  ∀ (α : Type) [Finite α] (r : ℝ), 0 < r →
    ∃ (W : C.Ob) (g : WordGrid W α Unit), W.rk = r ∧ g.Valid

end OAI.NumberTheory.BSD.RADCOM.C11
