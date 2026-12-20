module

public import OAI.NumberTheory.BSD.Cat.Mat.KLin
public import OAI.NumberTheory.BSD.Cat.NEnd

/-!
# Scalars and n-ary tensor

A compatible scalar acts on an n-ary tensor through any one of its factors.
-/

public section
namespace OAI.NumberTheory.ShaFiniteness.Stage.KLin
open Obj

variable {C : Stage} [C.Tensor] {K ι : Type*}

section One
variable [Semiring K] (S : C.KLin K) [Finite ι]

lemma tensorOneEnd_map (X : ι → C.Obj) (i : ι) (r : K) :
    tensorOneEnd X i (S.map (X i) r) = S.map (tensor X) r := by
  apply Hom.ext
  intro x
  apply (show Function.Injective (tensorSplit i X).hom from (tensorSplit i X).injective)
  rw [(tensorSplit_tensorOneEnd_sq X i _).w_apply, S.comm_apply, S.map_tens]

variable {X Y : ι → C.Obj}

lemma tensor_act_of_eq (r : K) (i : ι) {g f : ∀ j, X j ⟶ₒ Y j}
    (hi : g i = S.act r (f i)) (h : ∀ j, j ≠ i → g j = f j) :
    Hom.tensor g = S.act r (Hom.tensor f) := by
  classical
  rw [Scalars.act, ← S.tensorOneEnd_map Y i, tensorOneEnd_apply, ← Hom.tensor_comp]
  apply congrArg Hom.tensor
  funext j
  rcases eq_or_ne j i with rfl|hne
  · rw [Pi.mulSingle_eq_same]
    exact hi
  · rw [Pi.mulSingle_eq_of_ne hne]
    exact h _ hne

lemma act_tensor [DecidableEq ι] (r : K) (i : ι) (f : ∀ j, X j ⟶ₒ Y j) :
    S.act r (Hom.tensor f) = Hom.tensor (Function.update f i (S.act r (f i))) :=
  (S.tensor_act_of_eq r i (by simp) (by simp +contextual)).symm

end One

variable [CommSemiring K] (S : C.KLin K) [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
lemma tensor_map (X : ι → C.Obj) (r : ι → K) :
    Hom.tensor (fun i => S.map (X i) (r i)) = S.map (tensor X) (∏ i, r i) := by
  rw [← tensorEnd_apply, tensorEnd_prod,
    ← Finset.noncommProd_eq_prod, Finset.map_noncommProd]
  exact Finset.noncommProd_congr rfl (fun _ _ => S.tensorOneEnd_map ..) _

lemma tensor_act {X Y : ι → C.Obj} (r : ι → K) (f : ∀ i, X i ⟶ₒ Y i) :
    Hom.tensor (fun i => S.act (r i) (f i)) = S.act (∏ i, r i) (Hom.tensor f) := by
  simp only [Scalars.act, Hom.tensor_comp, tensor_map]

end OAI.NumberTheory.ShaFiniteness.Stage.KLin
