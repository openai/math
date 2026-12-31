module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Circuit.CircuitMap

/-!
# Fresh test coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Circuit

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
    {I : Type*} (C : Circuit L I)

/-- Splits against return projections on a given set. -/
def Spare (s : Finset I) (x : L) := ∀ i ∈ s, (C.pair i).ret.Splits x

lemma spare_dom (s t) : C.Spare s (C.dom t) := fun _ _ => C.ret_dom ..

lemma ret_op {i j} (ne : i ≠ j) : Commute (C.pair i).ret.op (C.pair j).op :=
  let h := C.cross ne
  h.rr.mul_right h.re

variable {C} {s : Finset I} {x y : L}

protected lemma Spare.inf (hx : C.Spare s x) (hy : C.Spare s y) : C.Spare s (x ⊓ y) :=
  fun _ h => (hx _ h).inf (hy _ h)
protected lemma Spare.sup (hx : C.Spare s x) (hy : C.Spare s y) : C.Spare s (x ⊔ y) :=
  fun _ h => (hx _ h).sup (hy _ h)

lemma Spare.img (hx : C.Spare s x) {j} (hj : j ∉ s) :
    C.Spare s ((C.pair j).op.img x) :=
  fun _ h => (hx _ h).img (C.ret_op (ne_of_mem_of_not_mem h hj))

lemma Spare.pre (hx : C.Spare s x) {j} (hj : j ∉ s) :
    C.Spare s ((C.pair j).op.pre x) :=
  fun _ h => (hx _ h).pre (C.ret_op (ne_of_mem_of_not_mem h hj))

open Finset

lemma Spare.dom_img (hx : C.Spare s x) {j} (hj : j ∉ s) :
    (C.pair j).op.img (C.dom s ⊓ x) = C.dom s ⊓ (C.pair j).op.img x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    have h := C.ret_op (ne_of_mem_of_not_mem (mem_insert_self ..) hj)
    have a := (C.ret_dom i s).inf (hx i (mem_insert_self ..))
    specialize ih (fun _ m => hx _ (mem_insert_of_mem m))
      (fun m => hj (mem_insert_of_mem m))
    rw [dom_insert,inf_assoc,inf_assoc, ← ih,
      ← Proj.img_eq _ a,← End.mul_img, ← h.eq, End.mul_img,
      Proj.img_eq _ (a.img h)]

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Circuit
