module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Presentation
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnBox
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Limited
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Link
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Compare
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# Which presentations realize columns

Using an anchor to identify coordinates; using columns of units to
produce amplified presentations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

set_option linter.unusedSectionVars false

variable {N G : Sheet} {Φ : N.Map G} {M : G.Ob}
    {C C' J : Type} [Fintype C] [Fintype C'] [Fintype J]
namespace Pr
open Ob Arr
variable [G.Tensor] {X Y : G.Ob}

/-- The second presentation serves as anchor to identify the coordinates. -/
structure Table (p a : Pr Φ M C) (A : X.Col) : Prop where
  on : p.On A.total
  inc (i) : a.Arrow p (A.inc i)
  pr (i) : p.Arrow a (A.pr i)

variable {p q a : Pr Φ M C} {A : X.Col}

theorem Table.id (h : p.Table a A) (k : q.Table a A) : p.Arrow q A.total.id := by
  rw [← A.stack.sum_inc_pr]
  refine Chart.Limited.sumAll_closed _ (h.on.zero k.on) (fun _ _ => Arrow.add)
    (fun i => (A.inc_on i).comp (A.pr_on i)) ?_
  exact fun i => (k.inc i).comp (h.pr i)

theorem On.one (h : a.On X) : a.Table a X.oneCol :=
  ⟨h, fun _ => h.id, fun _ => h.id⟩

theorem Table.toRoot (h : p.Table a X.oneCol) : p.Arrow a X.id := h.pr ()

theorem Table.ofRoot (h : p.Table a X.oneCol) : a.Arrow p X.id := h.inc ()

theorem Table.inc_of (h : p.Table a A) (k : q.Table a X.oneCol) (i) :
    q.Arrow p (A.inc i) :=
  comp_id (A.inc_on i).src ▸ (h.inc i).comp k.toRoot

theorem Table.pr_to (h : p.Table a A) (k : q.Table a X.oneCol) (i) :
    p.Arrow q (A.pr i) :=
  id_comp (A.pr_on i).tgt ▸ k.ofRoot.comp (h.pr i)

theorem Table.reanchor (h : p.Table q A) (k : q.Table a X.oneCol) :
    p.Table a A :=
  ⟨h.on, fun i => comp_id (A.inc_on i).src ▸ (h.inc i).comp k.ofRoot,
    fun i => id_comp (A.pr_on i).tgt ▸ k.toRoot.comp (h.pr i)⟩

theorem Table.repart (h : p.Table a A) {f : G.Arr} (hf : f :ₒ Y ⟶ X)
    {i : f.Iso} (k : q.Isom a f) :
    p.Table q (A.repart hf i) :=
  ⟨h.on, fun i => (h.inc i).comp k.hom, fun i => k.inv.comp (h.pr i)⟩

theorem Table.move_one (h : p.Table a X.oneCol) {f : G.Arr} (hf : f :ₒ Y ⟶ X)
    (k : q.Isom a f) :
    (p.move f.inv).Table q Y.oneCol := by
  have hp : p.On X := h.on
  have g : f.inv :ₒ X ⟶ Y := by wt
  have t := hp.move_isom g k.iso.inv
  refine ⟨hp.move g k.iso.inv, fun _ => ?_, fun _ => ?_⟩
  · have H := t.hom.comp (h.ofRoot.comp k.hom)
    rw [id_comp hf.tgt, k.iso.inv_comp, hf.src] at H
    exact H
  · have H := k.inv.comp (h.toRoot.comp t.inv)
    rw [k.iso.inv_inv, id_comp hf.tgt, k.iso.inv_comp, hf.src] at H
    exact H

theorem Table.rename (h : p.Table a A) (e : C ≃ J) : (p.rename e).Table (a.rename e) A :=
  ⟨h.on.rename e, fun i => (h.inc i).rename e, fun i => (h.pr i).rename e⟩

variable [G.Biexact] [N.Tensor] [Φ.Sym]

theorem Table.mix (h : p.Table a A) {B : Y.Col} {q b : Pr Φ M C'}
    (k : q.Table b B) (e : C ⊕ C' ≃ J) :
    (p.mix q e).Table (a.mix b e) (A.tensor B) :=
  ⟨h.on.mix k.on e, fun i => (h.inc i.1).mix (k.inc i.2) e, fun i => (h.pr i.1).mix (k.pr i.2) e⟩

theorem Table.mix_one (h : p.Table a X.oneCol) {q b : Pr Φ M C'}
    (k : q.Table b Y.oneCol) (e : C ⊕ C' ≃ J) :
    (p.mix q e).Table (a.mix b e) (X * Y).oneCol :=
  ⟨h.on.mix k.on e, fun _ => by rw [oneCol_inc, id_mul]; exact h.ofRoot.mix k.ofRoot e,
    fun _ => by rw [oneCol_pr, id_mul]; exact h.toRoot.mix k.toRoot e⟩

/-- Amplify the presentation to any column by an external factor. -/
theorem On.exists_amp [G.Length] (h : p.On X) (one : (1 : G.Ob).rk = 1) (A : X.Col) :
    ∃ (z : Φ.Link) (f : G.Arr), z.tgt.rk = Nat.card A.I ∧
      (f :ₒ X * z.tgt ⟶ A.total) ∧ f.Iso ∧ ((p.amp z).move f).Table p A := by
  let := Fintype.ofFinite A.I
  let s := (1 : N.Ob).colsStack A.I
  let t := (1 : G.Ob).colsStack A.I
  have it (i) : t.part i = 1 := rfl
  let z := s.link t (fun _ => (1 : Φ.Link))
  have link : Map.LinkedStack s t (fun _ => 1) z :=
    s.linkedStack t _ (fun _ => rfl) (fun _ => rfl)
  let w := t.tensorLeft X
  have hw : w.part = A.stack.part := funext fun i => by
    change X * t.part i = _
    rw [it, mul_one, A.part]
  let f := w.compare A.stack
  have hf : f :ₒ X * z.tgt ⟶ A.total := by rw [link.tgt]; exact w.compare_on A.stack
  have i := w.iso_compare A.stack hw
  refine ⟨z,f, ?_, hf, i, (h.amp z).move hf i, ?_, ?_⟩
  · simp [link.tgt, t.rk_total, it, one, Nat.card_eq_fintype_card]
  · intro j
    have e := h.id.amp 1 z (link.inc_on j)
    rw [link.arr_inc, amp_one] at e
    change p.Arrow _ (A.stack.inc j)
    rw [← w.compare_inc _ hw]
    exact ((h.amp z).move_isom hf i).hom.comp e
  · intro j
    have e := h.id.amp z 1 (link.pr_on j)
    rw [link.arr_pr, amp_one] at e
    change Arrow _ _ (A.stack.pr j)
    rw [← A.stack.pr_compare w hw.symm, ← w.inv_compare _ hw]
    exact e.comp ((h.amp z).move_isom hf i).inv

end Pr
end OAI.NumberTheory.BSD.RADCOM.C10
