module

public import OAI.NumberTheory.Langlands.CellCoord
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Gap law for padding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Bare

open CategoryTheory.Langlands

open scoped Ac
open LForm

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}]
  {P Q : FG C} {L : LForm P} {M : LForm Q}


lemma gap_pad (h : len (FG C) Q = 1) (x y : Cell L) (z : Cell M) :
    gap (Cell.tensor x z) (Cell.tensor y z) = gap x y := by
  by_cases hp : 0 < len (FG C) P
  · obtain ⟨A,⟨a⟩⟩ := L.exists_coord hp
    obtain ⟨B,⟨b⟩⟩ := M.exists_coord (by rw [h]; exact one_pos)
    obtain ⟨u,rfl⟩ := a.place.surjective x
    obtain ⟨v,rfl⟩ := a.place.surjective y
    obtain ⟨w,rfl⟩ := b.place.surjective z
    have hB : B.dim = 1 := b.len_eq_dim.symm.trans h
    rw [a.gap_place, EBT.Cell.gap_eq, Cell.val_tensor, Cell.val_tensor]
    simp only [a.val_place, b.val_place, CForm.tensor_reframe, CForm.egap_reframe,
      ← Row.val_asCell_mul]
    rw [← EBT.Cell.gap_eq, Row.gap_asCell, LMS.gap_mul_left, Row.dim_mul, hB, mul_one]
  · rw [(L.cell_subsingleton hp).elim x y]; simp

lemma rk_pad (h : len (FG C) Q = 1) (x : Cell L) :
    rk (Cell.tensor x (0 : Cell M)) = rk x := by
  have hf := gap_pad h x 0 (0 : Cell M)
  have hb := gap_pad h 0 x (0 : Cell M)
  rw [Cell.tensor_zero, gap, gap] at hf hb
  rw [EBT.Cell.rk_zero, EBT.Cell.rk_zero, inf_comm 0, inf_comm 0] at hb
  linarith

end Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
