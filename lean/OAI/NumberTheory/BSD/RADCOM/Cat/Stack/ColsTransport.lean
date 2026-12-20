module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Link
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal

/-! Transport of columns across links and strict maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet}
open scoped Classical


namespace Map
variable {D : Sheet} {X Y : C.Ob} {f : C.Arr}

namespace Link
variable {F : C.Map D} (l m : F.Link) (ι : Type*) [Finite ι]

def cols : F.Link := sum (fun _ : ι => l)

@[simp, wt] theorem src_cols : (l.cols ι).src = l.src.cols ι := rfl
@[simp, wt] theorem tgt_cols : (l.cols ι).tgt = l.tgt.cols ι := rfl

theorem linkedStack_cols :
    LinkedStack (l.src.colsStack ι) (l.tgt.colsStack ι) (fun _ => l) (l.cols ι) :=
  linkedStack_sum _

theorem arr_cols (hf : f :ₒ l.src ⟶ m.src) :
    (l.cols ι).arr (m.cols ι) (f.cols ι) = (l.arr m f).cols ι := by
  rw [Arr.cols_eq ι hf,Arr.cols_eq ι (l.arr_on m f)]
  exact (l.linkedStack_cols ι).arr_diag (m.linkedStack_cols ι)
    (f := fun _ => f) (fun _ => hf)

theorem cmp_cols (h : l.src = m.src) :
    (l.cols ι).cmp (m.cols ι) = (l.cmp m).cols ι := by
  rw [← l.arr_id_cmp m (X := l.src) rfl, ← l.arr_cols m ι (by simp [h]),
      Arr.cols_id, ← src_cols, arr_id_cmp _ _ rfl]

theorem cut_cols_box [F.PP] (h : l.src = X) (U : ι → C.Cut) :
    (l.cols ι).cut ((X.colsStack ι).box U) =
      (l.tgt.colsStack ι).box (fun i => l.cut (U i)) := by
  subst X; exact (l.linkedStack_cols ι).cut_box U

end Link

variable (F : C.Map D) (ι : Type*) [Finite ι]

@[wt] theorem dom_cols (d : F.Dom X) : F.Dom (X.cols ι) :=
  F.dom_total (X.colsStack ι) (fun _ => d)

variable [F.StrictAdd]

theorem send_colsStack (d : F.Dom X) :
    (X.colsStack ι).send F (fun _ => d) = (F.ob X).colsStack ι :=
  F.send_stack _ _

theorem map_colsStack [F.Total] (X : C.Ob) :
    (X.colsStack ι).map F = (F.ob X).colsStack ι :=
  F.map_stack _

@[wt] theorem ob_cols (d : F.Dom X) : F.ob (X.cols ι) = (F.ob X).cols ι :=
  congrArg Stack.total (F.send_colsStack ι d)

theorem link_cols (d : F.Dom X) :
    F.link (X.cols ι) = (F.link X).cols ι :=
  F.link_stack (fun _ => X) fun _ => d

theorem arr_cols_inc (d : F.Dom X) (i) :
    F.arr ((X.colsStack ι).inc i) = ((F.ob X).colsStack ι).inc i :=
  F.arr_stack_inc (fun _ => X) (fun _ => d) i

theorem arr_cols_pr (d : F.Dom X) (i) :
    F.arr ((X.colsStack ι).pr i) = ((F.ob X).colsStack ι).pr i :=
  F.arr_stack_pr (fun _ => X) (fun _ => d) i

theorem arr_colsMap (d : F.Dom X) (e : F.Dom Y) (hf : f :ₒ X ⟶ Y) :
    F.arr (X.colsMap Y ι f) = (F.ob X).colsMap (F.ob Y) ι (F.arr f) := by
  unfold Ob.colsMap
  rw [F.arr_diag _ _ (fun _ => d) (fun _ => e),
      F.send_colsStack, F.send_colsStack]
  exact fun _ => hf

theorem arr_cols (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr (f.cols ι) = (F.arr f).cols ι := by
  rw [Arr.cols, F.arr_colsMap ι d e ⟨rfl,rfl⟩, Ob.colsMap_eq]
  simp

theorem cut_cols_box [F.PP] (d : F.Dom X) {U : ι → C.Cut} (h : ∀ i, U i ≤ X.full) :
    F.cut ((X.colsStack ι).box U) = ((F.ob X).colsStack ι).box (fun i => F.cut (U i)) := by
  rw [F.cut_stack_box _ (fun _ => d), F.send_colsStack]
  exact h

variable [F.Total]

theorem ob_colsT (X : C.Ob) : F.ob (X.cols ι) = (F.ob X).cols ι :=
  F.ob_cols ι (F.dom_all X)

theorem arr_colsT (f : C.Arr) : F.arr (f.cols ι) = (F.arr f).cols ι :=
  F.arr_cols ι (F.dom_all _) (F.dom_all _)

end Map
end OAI.NumberTheory.BSD.RADCOM.Sheet
