module

public import OAI.NumberTheory.BSD.Cat.Tensor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Volumes of n-ary tensor products
-/

public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

open BSD.Cat

variable {C : Stage} [C.Tensor] [C.TensorVol] {n : ℕ}

lemma vol_fold (X : Fin n → C.Obj) : (fold X).vol = ∏ i, (X i).vol := by
  induction n with
  | zero =>
    change C.unit.vol = _
    simp
  | succ n ih =>
    change (X 0 ⊗ₒ fold (fun i : Fin n => X i.succ)).vol = _
    rw [TensorVol.vol_tens, ih, Fin.prod_univ_succ]

lemma vol_pack (X : Fin n → C.Obj) : (pack X).vol = ∏ i, (X i).vol :=
  (packFoldIso X).vol_eq.symm.trans (vol_fold X)

variable {ι : Type*}

@[simp] lemma vol_tensor [Fintype ι] (X : ι → C.Obj) :
    (tensor X).vol = ∏ i, (X i).vol := by
  rw [tensor, vol_pack]
  exact (enumFin ι).prod_comp fun i => (X i).vol

lemma vol_tensor_pos [Finite ι] {X : ι → C.Obj} (hX : ∀ i, 0 < (X i).vol) :
    0 < (tensor X).vol := by
  cases nonempty_fintype ι
  rw [vol_tensor]
  exact Finset.prod_pos fun _ _ => hX _

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
