module

public import OAI.NumberTheory.BSD.Cat.Direct.Basic
import OAI.NumberTheory.BSD.Cat.NAdd
import OAI.NumberTheory.BSD.Cat.NaryBasic

/-!
# N-ary tensors of direct sum decompositions
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Direct

open Obj

variable {C : Stage} [C.Tensor]
variable {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
variable {X : ι → C.Obj} {Y : ∀ i, κ i → C.Obj}
variable (d : ∀ i, Direct (X i) (Y i))

/-- Decomposition indexed by all choices of blocks across sites. -/
def tensor :
    Direct (Obj.tensor X) (fun a : ∀ i, κ i => Obj.tensor (fun i => Y i (a i))) where
  inj a := Hom.tensor fun i => (d i).inj (a i)
  proj a := Hom.tensor fun i => (d i).proj (a i)
  same a := by simp
  ne {a b} h := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [← Hom.tensor_comp]
    exact Hom.tensor_zero i ((d i).ne hi)
  sum := by
    classical
    cases nonempty_fintype ι
    let (i : ι) := Fintype.ofFinite (κ i)
    rw [finsum_eq_sum_of_fintype]
    simp only [← Hom.tensor_comp,
      ← Hom.tensor_sum (fun i j => (d i).inj j ∘ₒ (d i).proj j), sum_univ, tensor_id]

@[simp] lemma inj_tensor (a : ∀ i, κ i) :
    (tensor d).inj a = Hom.tensor fun i => (d i).inj (a i) := rfl
@[simp] lemma proj_tensor (a : ∀ i, κ i) :
    (tensor d).proj a = Hom.tensor fun i => (d i).proj (a i) := rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Direct
