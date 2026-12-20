module

public import OAI.NumberTheory.BSD.Cat.NEnd
public import OAI.NumberTheory.BSD.C08.Slot.PairAction
public import OAI.NumberTheory.BSD.C08.Slot.Nary
import OAI.NumberTheory.BSD.C08.Slot.Canonical

/-!
# Endomorphism actions at tensor slots

`Slot.single` induces the single-factor action on an n-fold tensor.
We get general assembly formulas: to act at any tensor slot by a
tensor of endomorphisms, multiply the actions at its constituent slots.
-/

public section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot

open Obj

variable {C : Stage} [C.Tensor] [Core C]
variable {ι : Type*} {A : C.Obj} {X Y : ι → C.Obj}

variable [C.TensorVol] [C.Strict]

lemma single_end [Finite ι] (X : ι → C.Obj) (i : ι) (f : (X i).End) :
    (single X i).end f = tensorOneEnd X i f := by
  rw [single_eq]
  exact of_end_eq_of_sq (tensorSplit_tensorOneEnd_sq X i f).vinv

open Finset

lemma tensor_eq_prod [Fintype ι] (f : ∀ i, (X i).End) :
    Hom.tensor f = univ.noncommProd (fun i => (single X i).end (f i))
      (fun _ _ _ _ h => (joint_single X).commute h _ _) := by
  apply (tensorEnd_prod X f).trans
  exact noncommProd_congr rfl (fun i _ => (single_end X i (f i)).symm) _

set_option backward.isDefEq.respectTransparency false in
lemma end_tensor [Fintype ι] (p : Slot (Obj.tensor X) A) (f : ∀ i, (X i).End) :
    p.end (Hom.tensor f) = univ.noncommProd (fun i => (p.comp (single X i)).end (f i))
      (fun _ _ _ _ h => (((joint_single X).apart h).post p).commute ..) := by
  rw [tensor_eq_prod, map_noncommProd]
  exact noncommProd_congr rfl (fun i _ => (comp_end p _ (f i)).symm) _

lemma join_end_tensor [Fintype ι] (p : ∀ i, Slot (X i) A) (hp : Joint p) (f : ∀ i, (X i).End) :
    (join p hp).end (Hom.tensor f) = univ.noncommProd (fun i => (p i).end (f i))
      (fun _ _ _ _ h => hp.commute h _ _) := by
  rw [end_tensor]
  refine noncommProd_congr rfl (fun i _ => ?_) _
  rw [join_comp_single]

lemma tensor_end [Finite ι] (p : ∀ i, Slot (X i) (Y i)) (f : ∀ i, (X i).End) :
    (tensor p).end (Hom.tensor f) = Hom.tensor fun i => (p i).end (f i) := by
  let := Fintype.ofFinite ι
  rw [end_tensor, tensor_eq_prod]
  refine noncommProd_congr rfl (fun i _ => ?_) _
  rw [tensor_comp_single, comp_end]

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
