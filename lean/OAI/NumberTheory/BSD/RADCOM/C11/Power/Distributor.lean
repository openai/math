module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnBox
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus

/-!
# Distributor isometries for column boxes

Both distributor conditions of `Boxed` are automatic in column charts.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {C : Sheet}

namespace Chart.Columns
variable {X Y Z : C.Ob} {c : Chart Z.columnShell ℝ} {f : C.Arr}
    (h : c.Columns) (hl : c.Law)
include h hl


theorem match_of_inc {A B : Z.Col} (e : A.I ≃ B.I) (hf : f :ₒ A.total ⟶ B.total)
    (hi : ∀ i, f ⊚ A.inc i = B.inc (e i)) : c.Match A B f := by
  have q := h.isom_compare hl A B (.refl _) e
  rw [Stack.reindex_refl] at q
  have part : A.stack.part = (B.stack.reindex e).part :=
    funext fun i => (A.part i).trans (B.part (e i)).symm
  have eq : f = A.stack.compare (B.stack.reindex e) :=
    A.stack.inc_ext hf (Stack.compare_on ..) fun i =>
      (hi i).trans (Stack.compare_inc _ _ part i).symm
  exact eq.symm ▸ q.toMatch hl

open Ob Arr
variable [C.Tensor] (hf : f :ₒ Z ⟶ X * Y) (hi : f.Iso)


theorem plusMul (A A' : X.Col) (B : Y.Col) :
    c.Match ((columnBox hf hi).box (A.plus A') B)
      (Col.plus ((columnBox hf hi).box A B) ((columnBox hf hi).box A' B))
      (A.total.plusMul A'.total B.total) := by
  refine h.match_of_inc hl (Equiv.sumProdDistrib A.I A'.I B.I) (plusMul_on ..) ?_
  rintro ⟨i | i, j⟩
  · change (A.total.plusMul A'.total B.total) ⊚ (((A.total.inl A'.total ⊚ A.inc i) * B.inc j) ⊚ f) =
      ((A.total * B.total).inl (A'.total * B.total)) ⊚ (A.inc i * B.inc j ⊚ f)
    rw [← id_comp (B.inc_on j).tgt]
    rwₒ [comp_mul_comp, id_comp, comp_assoc, ← comp_assoc _ _ _,
      plusMul_inl]
  · change (A.total.plusMul A'.total B.total) ⊚ (((A.total.inr A'.total ⊚ A'.inc i) * B.inc j) ⊚ f) =
      ((A.total * B.total).inr (A'.total * B.total)) ⊚ (A'.inc i * B.inc j ⊚ f)
    rw [← id_comp (B.inc_on j).tgt]
    rwₒ [comp_mul_comp, id_comp, comp_assoc, ← comp_assoc _ _ _,
      plusMul_inr]


theorem mulPlus (A : X.Col) (B B' : Y.Col) :
    c.Match ((columnBox hf hi).box A (B.plus B'))
      (Col.plus ((columnBox hf hi).box A B) ((columnBox hf hi).box A B'))
      (A.total.mulPlus B.total B'.total) := by
  refine h.match_of_inc hl (Equiv.prodSumDistrib A.I B.I B'.I) (mulPlus_on ..) ?_
  rintro ⟨i, j | j⟩
  · change (A.total.mulPlus B.total B'.total) ⊚
      ((A.inc i * (B.total.inl B'.total ⊚ B.inc j)) ⊚ f) =
      ((A.total * B.total).inl (A.total * B'.total)) ⊚ (A.inc i * B.inc j ⊚ f)
    rw [← id_comp (A.inc_on i).tgt]
    rwₒ [comp_mul_comp, id_comp, comp_assoc, ← comp_assoc _ _ _, mulPlus_inl]
  · change (A.total.mulPlus B.total B'.total) ⊚
      ((A.inc i * (B.total.inr B'.total ⊚ B'.inc j)) ⊚ f) =
      ((A.total * B.total).inr (A.total * B'.total)) ⊚ (A.inc i * B'.inc j ⊚ f)
    rw [← id_comp (A.inc_on i).tgt]
    rwₒ [comp_mul_comp, id_comp, comp_assoc, ← comp_assoc _ _ _, mulPlus_inr]

end Chart.Columns

end OAI.NumberTheory.BSD.RADCOM
