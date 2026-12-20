module

public import OAI.NumberTheory.BSD.C11.GradeColumn.Sheet
public import OAI.NumberTheory.BSD.C09.Chart.SheetTensor
public import OAI.NumberTheory.BSD.C11.Mural.Grid

/-! Column grading commutes with tensoring. -/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {C : Stage} [C.Tensor] [C.TensorFlat]
variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ]
variable {X X' Y Y' : C.Obj}

namespace Mural

variable [Finite ι] [Finite κ] {m : Mural ι X X'} {n : Mural κ Y Y'}
variable {s : Sheet X} {t : Sheet Y} {s' : Sheet X'} {t' : Sheet Y'}
variable {e : s.idx ≃ s'.idx} {d : t.idx ≃ t'.idx}
variable {p : Mural ι s.obj s'.obj} {q : Mural κ t.obj t'.obj}

lemma Columns.tens (h : m.Columns s s' e p) (h' : n.Columns t t' d q) :
    (m.tens n).Columns (s.tens t (.refl _)) (s'.tens t' (.refl _)) (e.prodCongr d)
      (p.tens q) := by
  apply Columns.of_tracks
  rintro ⟨i,j⟩
  rw [Sheet.coord_tens, Sheet.coord_tens]
  exact (h.tracks i).tens_id (h'.tracks j)

lemma sheet_tens (m : Mural ι X X') (n : Mural κ Y Y') (e : s.idx ≃ s'.idx) (d : t.idx ≃ t'.idx) :
    (m.tens n).sheet (s.tens t (.refl _)) (s'.tens t' (.refl _)) (e.prodCongr d)
      = (m.sheet s s' e).tens (n.sheet t t' d) :=
  ((m.columns_sheet _ _ _).tens (n.columns_sheet _ _ _)).eq_sheet.symm

end Mural

namespace ColumnChart

variable [C.TensorVol] [C.Full]
variable [Fintype ι] [Fintype κ]
variable {D : ColumnChart X} {E : ColumnChart Y} {F : ColumnChart (X ⊗ₒ Y)}
variable {D' : ColumnChart X'} {E' : ColumnChart Y'} {F' : ColumnChart (X' ⊗ₒ Y')}
variable {m : Mural ι X X'} {n : Mural κ Y Y'}
variable {q : ι → ℝ} {r : κ → ℝ}

/-- Column tensor rule after grading, given compatible grading at
each of the three charts. -/
lemma Warps.grades (w : D.Warps E F (.refl _))
    (hD : D.Grades D' m q) (hE : E.Grades E' n r)
    (hF : F.Grades F' (m.tens n) (fun ij => q ij.1 + r ij.2)) :
    D'.Warps E' F' (.refl _) := by
  intro s' t'
  let s := Sheet.copies X s'.idx
  let t := Sheet.copies Y t'.idx
  have a := m.columns_sheet s s' (.refl _)
  have b := n.columns_sheet t t' (.refl _)
  exact (w s t).grades (hD.columns a) (hE.columns b) (hF.columns (a.tens b))

end ColumnChart
end OAI.NumberTheory.BSD
