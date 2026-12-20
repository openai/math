module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Law
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ

/-!
# Word symmetries

We discharge the implicit iso conditions of the word laws, and provide
column operations to actually use these laws (groups, splits, renames).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {C : Sheet} [C.Tensor]

namespace Sheet.Ob

section Single
variable (W : C.Ob) {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem wordRename_iso (e : J ≃ I) : (W.wordRename e).Iso :=
  iso_reTen ..

theorem wordSplit_iso (e : J ⊕ K ≃ I) : (W.wordSplit e).Iso :=
  iso_splitTen ..

theorem wordGroup_iso (e : J × K ≃ I) : (W.wordGroup e).Iso :=
  iso_groupTen ..

theorem wordAppend_on (e : J ⊕ Unit ≃ I) :
    W.wordSplit e :ₒ W.word I ⟶ W.word J * W := by
  simpa only [word_unary] using W.wordSplit_on e

theorem wordAppend_inv_on (e : J ⊕ Unit ≃ I) :
    (W.wordSplit e).inv :ₒ W.word J * W ⟶ W.word I :=
  ⟨(Arr.src_inv _).trans (W.wordAppend_on _).tgt, (Arr.tgt_inv _).trans (W.wordAppend_on _).src⟩

/-- Column box of a split. -/
def wordBox (e : J ⊕ K ≃ I) :
    (W.word J).columnShell.Box (W.word K).columnShell (W.word I).columnShell :=
  columnBox (W.wordSplit_on e) (W.wordSplit_iso e)

def wordAppendBox (e : J ⊕ Unit ≃ I) :
    (W.word J).columnShell.Box W.columnShell (W.word I).columnShell :=
  columnBox (W.wordAppend_on e) (W.wordSplit_iso e)

variable {W}

abbrev Col.rename (A : (W.word J).Col) (e : J ≃ I) : (W.word I).Col :=
  A.repart (W.wordRename_on e) (W.wordRename_iso e)

abbrev Col.flatten (A : ((W.word K).word J).Col) (e : J × K ≃ I) : (W.word I).Col :=
  A.repart (W.wordGroup_on e) (W.wordGroup_iso e)

end Single

end Sheet.Ob

namespace C11.Words

variable [C.Length] [C.Rectangle]

variable {U : Type} {W : C.Ob} {w : Words W U}
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]

theorem Law.rename (h : w.Law) (e : J ≃ I) (p : I → U) (A : (W.word J).Col) :
    ((w.chart p).D (A.rename e)).Same ((w.chart (p ∘ e)).D A) :=
  h.rename' e p A (W.wordRename_iso e)

theorem Law.boxed (h : w.Law) (e : J ⊕ K ≃ I) (p : I → U) :
    (w.chart (p ∘ e ∘ Sum.inl)).Boxed (w.chart (p ∘ e ∘ Sum.inr)) (w.chart p)
      (W.wordBox e) :=
  h.boxed' e p (W.wordSplit_iso e)

theorem Spectator.cyl [Zero U] (h : w.Spectator) (e : J ⊕ K ≃ I) (p : I → U)
    (hz : p ∘ e ∘ Sum.inr = 0) :
    (w.chart (p ∘ e ∘ Sum.inl)).Cyl (w.chart (I := K) 0) (w.chart p)
      (W.wordBox e) :=
  h.cyl' e p (W.wordSplit_iso e) hz

end C11.Words
end OAI.NumberTheory.BSD.RADCOM
