module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Map

/-! Convenience API for total Maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


variable {D : Sheet} {X Y : C.Ob}

namespace Stack
variable [Finite ι] [Finite κ] (s : C.Stack ι) (F : C.Map D) [F.Total]

/-- Transport for a total functor. -/
def map : D.Stack ι := s.send F fun _ => F.dom_all _

theorem map_eq_send : s.map F = s.send F (fun _ => F.dom_all _) := rfl
theorem via_eq_map : s.via F = s.map F := s.via_eq_send _ _

@[simp, wt] theorem map_total : (s.map F).total = F.ob s.total := rfl
@[simp, wt] theorem map_part : (s.map F).part = fun i => F.ob (s.part i) := rfl
@[wt] theorem map_part_apply (i) : (s.map F).part i = F.ob (s.part i) := rfl
@[simp] theorem map_inc (i) : (s.map F).inc i = F.arr (s.inc i) := rfl
@[simp] theorem map_pr (i) : (s.map F).pr i = F.arr (s.pr i) := rfl
theorem map_reindex (e : κ ≃ ι) : (s.reindex e).map F = (s.map F).reindex e := rfl

end Stack

namespace Map
variable (F : C.Map D) [F.Total]

theorem arr_sumT {s : Finset ι} {f : ι → C.Arr} (hf : ∀ i ∈ s, f i :ₒ X ⟶ Y) :
    F.arr (X.sum Y s f) = (F.ob X).sum (F.ob Y) s (fun i => F.arr (f i)) :=
  F.arr_sum (F.dom_all _) (F.dom_all _) hf

variable [Finite ι] [Finite κ]

theorem arr_sumAllT {f : ι → C.Arr} (hf : ∀ i, f i :ₒ X ⟶ Y) :
    F.arr (X.sumAll Y f) = (F.ob X).sumAll (F.ob Y) (fun i => F.arr (f i)) :=
  F.arr_sumAll (F.dom_all _) (F.dom_all _) hf

variable (s t : C.Stack ι)

theorem arr_liftT
    {f : ι → C.Arr} (hf : ∀ i, f i :ₒ X ⟶ s.part i) :
    F.arr (s.lift X f) = (s.map F).lift (F.ob X) (fun i => F.arr (f i)) :=
  F.arr_lift s (fun _ => F.dom_all _) (F.dom_all _) hf

theorem arr_descT
    {f : ι → C.Arr} (hf : ∀ i, f i :ₒ s.part i ⟶ X) :
    F.arr (s.desc X f) = (s.map F).desc (F.ob X) (fun i => F.arr (f i)) :=
  F.arr_desc s (fun _ => F.dom_all _) (F.dom_all _) hf

theorem arr_diagT
    {f : ι → C.Arr} (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    F.arr (s.diag t f) = (s.map F).diag (t.map F) (fun i => F.arr (f i)) :=
  F.arr_diag s t (fun _ => F.dom_all _) (fun _ => F.dom_all _) hf

theorem arr_matT (u : C.Stack κ)
    {f : κ → ι → C.Arr} (hf : ∀ j i, f j i :ₒ s.part i ⟶ u.part j) :
    F.arr (s.mat u f) = (s.map F).mat (u.map F) (fun j i => F.arr (f j i)) :=
  F.arr_mat s u (fun _ => F.dom_all _) (fun _ => F.dom_all _) hf

theorem arr_compareT
    (h : s.part = t.part) :
    F.arr (s.compare t) = (s.map F).compare (t.map F) :=
  F.arr_compare s t (fun _ => F.dom_all _) (fun _ => F.dom_all _) h

theorem cut_stack_boxT [F.PP]
    {U : ι → C.Cut} (h : ∀ i, U i ≤ (s.part i).full) :
    F.cut (s.box U) = (s.map F).box (fun i => F.cut (U i)) :=
  F.cut_stack_box s (fun _ => F.dom_all _) h

variable [F.StrictAdd]

theorem map_stack (X : ι → C.Ob) :
    (stack X).map F = stack (fun i => F.ob (X i)) :=
  F.send_stack X fun _ => F.dom_all _

theorem ob_stackT (X : ι → C.Ob) :
    F.ob (stack X).total = (stack fun i => F.ob (X i)).total :=
  F.ob_stack X fun _ => F.dom_all _

theorem arr_stack_incT (X : ι → C.Ob) (i) :
    F.arr ((stack X).inc i) = (stack fun i => F.ob (X i)).inc i :=
  F.arr_stack_inc X (fun _ => F.dom_all _) i

theorem arr_stack_prT (X : ι → C.Ob) (i) :
    F.arr ((stack X).pr i) = (stack fun i => F.ob (X i)).pr i :=
  F.arr_stack_pr X (fun _ => F.dom_all _) i

end Map
end OAI.NumberTheory.BSD.RADCOM.Sheet
