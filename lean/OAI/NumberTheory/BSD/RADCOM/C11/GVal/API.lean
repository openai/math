module

public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Coupled
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Selector
public import OAI.NumberTheory.BSD.RADCOM.C11.Word.Equiv
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.Selector.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnShift
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Law
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Matrix

/-!
# Coupling and selector API

* Compatibility with word products
* Calibration of selector pieces
* Degree shift law for cuts with known ranks on events
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet OAI.NumberTheory.HeckeWeil.AR

@[expose]
def Label.EventRanks {C : Sheet} [C.Length] [C.Ranked] {W : C.Ob}
    {α Λ : Type} [MeasurableSpace α] [Nonempty α]
    (L : Label W.End α) (A : W.Col) (P : Selector W.End Λ) (X : C.Cut) (n : Λ → ℤ) : Prop :=
  ∀ t E, L.event E * P {t} = L.event E →
    len (((L.column A).proj E).map X) = (n t : ℝ) * len (L.cut E)

namespace C11
open Word

section Bin
variable {S : Finset TBin} {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem wordBin_symm (h : ∀ T ∈ S, T.IsSymm) (t : I → S) : (wordBin t).IsSymm :=
  blocks_isSymm (fun i => h _ (t i).property)

theorem wordBin_unary (t : S) :
    (wordBin ((unaryLabel S).symm t)).submatrix (unaryCoord _) (unaryCoord _) = t.val := by
  ext i j
  simp [wordBin, unaryCoord_apply, unaryLabel_symm_apply]

theorem wordBin_rename (e : I ≃ J) (t : I → S) :
    (wordBin ((renameLabel e S).symm t)).submatrix (renameCoord e _) (renameCoord e _) =
      wordBin t := by
  ext p q
  simp [wordBin, renameLabel_symm, renameCoord_apply]

theorem wordBin_split (e : I ⊕ J ≃ K) (t : I → S) (u : J → S) :
    (wordBin ((splitLabel e S).symm (t,u))).submatrix (splitCoord e _) (splitCoord e _) =
      Matrix.fromBlocks (wordBin t) 0 0 (wordBin u) := by
  ext p q
  cases p <;> cases q <;> simp [wordBin, splitCoord_inl, splitCoord_inr]

end Bin
namespace CoupledPlane

section
variable {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Complete]
variable {W : C.Ob} {S : Finset TBin} {L : Label W.End GVal}
variable {β : Beta} {cen unc : Plane β W}

theorem columnShift (h : CoupledPlane S cen unc L)
    (hc : cen.words.Law) (hu : unc.words.Law)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (q x) :
    (L.power I).ColumnShift (cen.probe q x) (unc.probe q x)
      (fun y => quadM (GVal.wordG y) x) where
  law := hc.law (PProbe.arr q x)
  law' := hu.law (PProbe.arr q x)
  columns := hc.columns (PProbe.arr q x)
  columns' := hu.columns (PProbe.arr q x)
  integral := h.integral q x
  shifted := h.shifted q x

end


local macro "setup " w:ident s:ident l:ident β:ident c:ident u:ident ", " t:term : term =>
  `(∀ {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Complete] [C.ProductLength]
      {$w : C.Ob} {$s : Finset TBin} {$l : Label (Ob.End $w) GVal}
      {$β : Beta} {$c $u : Plane $β $w}, CoupledPlane $s $c $u $l → $t)

class API : Prop where
  sel_moment : setup W S L β cen unc,
    ∀ [Nonempty S] i j,
      ∑ t : S, len ((L.gradeSel S).cut {t}) * (t.val i j : ℝ) = 0
  wordSel_moment : setup W S L β cen unc,
    ∀ [Nonempty S] {I : Type} [Fintype I] [DecidableEq I] i j,
      ∑ t : I → S, len ((L.wordSel S I).cut {t}) * (wordBin t i j : ℝ) = 0
  sel_unary : setup W S L β cen unc,
    ∀ [Nonempty S] t,
      W.id ⊚ (L.gradeSel S {t}).arr =
      (L.wordSel S Unit {(unaryLabel S).symm t}).arr ⊚ W.id
  sel_rename : setup W S L β cen unc,
    ∀ [Nonempty S] {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) t,
      (W.wordRename e).inv ⊚ (L.wordSel S I {t}).arr =
      (L.wordSel S J {(renameLabel e S).symm t}).arr ⊚ (W.wordRename e).inv
  sel_split : setup W S L β cen unc,
    ∀ [Nonempty S] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
        (e : I ⊕ J ≃ K) t u,
      (W.wordSplit e).inv ⊚ ((L.wordSel S I {t}).arr * (L.wordSel S J {u}).arr) =
      (L.wordSel S K {(splitLabel e S).symm (t,u)}).arr ⊚ (W.wordSplit e).inv

  letter_integral : setup W S L β cen unc, ∀ p,
    L.Integral (cen.words.letter p) W.oneCol
  letter_shifted : setup W S L β cen unc, ∀ p A,
    (L.column A).Shifted ((cen.words.letter p).D A) ((unc.words.letter p).D A)
      (fun y => quadM y.g p.x)
  letter_columnShift : setup W S L β cen unc,
    cen.words.Law → unc.words.Law → ∀ p,
    L.ColumnShift (cen.words.letter p) (unc.words.letter p) (fun y => quadM y.g p.x)

  degree_shift : setup W S L β cen unc,
    ∀ [Nonempty S] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (w : I × Fin 2 → ℤ) (d : ℤ) {q x A X},
    (unc.probe q x).Reg A X →
    (L.power I).EventRanks A (L.wordSel S I) X (fun t => d + quadM (wordBin t) w) →
    (unc.probe q x).deg A X = (cen.probe q x).deg A X +
      (β : ℝ)⁻¹ * ∑ i, (∑ j, (w (i,j) : ℝ) * x (i,j)) ^ 2
  letter_degree_shift : setup W S L β cen unc,
    ∀ [Nonempty S] (w : Fin 2 → ℤ) (d : ℤ) {p A X},
    (unc.words.letter p).Reg A X →
    L.EventRanks A (L.gradeSel S) X (fun t => d + quadM t.val w) →
    (unc.words.letter p).deg A X = (cen.words.letter p).deg A X +
      (β : ℝ)⁻¹ * (∑ j, (w j : ℝ) * p.x j) ^ 2

export API (sel_moment wordSel_moment sel_unary sel_rename sel_split
  letter_integral letter_shifted letter_columnShift degree_shift letter_degree_shift)

end CoupledPlane
end C11
end OAI.NumberTheory.BSD.RADCOM
