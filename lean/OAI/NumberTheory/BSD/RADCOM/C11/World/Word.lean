module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Column
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Perm

/-!
# Words

We use all tensors and columns in a single ambient Sheet.

A **word** has a finite nonempty shape `I : Type`. Its carrier is the tensor
of that many copies of the letter `W`. The `Words` data are vertical degree
charts on arbitrary columns of words, with tests indexed by probe choices
`I → U`.

* `W.word I`: word object. Its column frames are `(W.word I).Col`.
  Arrows `wordSplit` etc. are aliases for `splitTen` etc.
* `W.Lat`: rank lattice of cuts in object. `c.lat A` degree on that lattice,
  `c.single` for one column.
* `Words W U`: basic scalar-data API; see also `Quat` and `Plane` (Probe.lean).
* `w.letter u`: access degree at literal letter `W`, probe `u`, by
  reinterpreting a column frame on `W` as one on the unary word `W.word Unit`.

Word data parameters use `[Fintype I] [DecidableEq I] [Nonempty I]`.
Objects themselves and structural arrows need only `Fintype`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {C : Sheet}

namespace Sheet.Ob

/-- Lattice of cuts at object W. -/
abbrev Lat (W : C.Ob) := ↥(Set.Iic W.full)

def Col.rebase {W X : C.Ob} (h : W = X) (A : W.Col) : X.Col where
  I := A.I
  stack := A.stack
  part i := (A.part i).trans h

variable [C.Tensor] (W : C.Ob) {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

abbrev word (W : C.Ob) (I : Type) [Fintype I] : C.Ob :=
  Finset.univ.ten fun _ : I => W

abbrev wordRename (e : J ≃ I) : C.Arr := reTen (fun _ => W) e
abbrev wordSplit (e : J ⊕ K ≃ I) : C.Arr := splitTen (fun _ => W) e
abbrev wordGroup (e : J × K ≃ I) : C.Arr := groupTen (fun _ => W) e

theorem word_unary : W.word Unit = W :=
  Finset.ten_univ_unique _ ()

def Col.asWord {W : C.Ob} (A : W.Col) : (W.word Unit).Col :=
  A.rebase W.word_unary.symm

theorem wordRename_on (e : J ≃ I) :
    W.wordRename e :ₒ W.word I ⟶ W.word J :=
  reTen_on ..

theorem wordSplit_on (e : J ⊕ K ≃ I) :
    W.wordSplit e :ₒ W.word I ⟶ W.word J * W.word K :=
  splitTen_on ..

theorem wordGroup_on (e : J × K ≃ I) :
    W.wordGroup e :ₒ W.word I ⟶ (W.word K).word J :=
  groupTen_on ..

end Sheet.Ob

namespace Chart
variable {V : Type*} {W X : C.Ob}

abbrev lat {S : Shell C} (c : Chart S V) (A : S.F) :
    Deg (S.η A).Lat V :=
  (c.D A).comap Subtype.val

/-- Like `Chart.row`, restricted to cuts under the object. -/
abbrev single (c : Chart W.columnShell V) : Deg W.Lat V :=
  c.lat W.oneCol

def rebase (h : W = X) (c : Chart W.columnShell V) : Chart X.columnShell V where
  D A := c.D (A.rebase h.symm)

def unword [C.Tensor] (c : Chart (W.word Unit).columnShell V) :
    Chart W.columnShell V :=
  c.rebase W.word_unary

theorem unword_D [C.Tensor] (c : Chart (W.word Unit).columnShell V) (A : W.Col) :
    c.unword.D A = c.D A.asWord := rfl

theorem unword_lat [C.Tensor] (c : Chart (W.word Unit).columnShell V) (A : W.Col) :
    c.unword.lat A = c.lat A.asWord := rfl

end Chart

namespace C11

variable [C.Tensor]

structure Words (W : C.Ob) (U : Type) where
  chart {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] :
    (I → U) → Chart (W.word I).columnShell ℝ

namespace Words

variable {W : C.Ob} {U : Type}

/-- Unary specialization. -/
def letter (w : Words W U) (u : U) : Chart W.columnShell ℝ :=
  (w.chart (fun _ : Unit => u)).unword

end Words
end C11
end OAI.NumberTheory.BSD.RADCOM
