module

public import OAI.NumberTheory.BSD.Cat.DiagOps
public import OAI.NumberTheory.BSD.Cat.Tensor
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
import OAI.NumberTheory.BSD.Cat.NAdd
import OAI.NumberTheory.BSD.Cat.NaryBasic

/-!
# Tensor products of diagonal decompositions
-/

public section

namespace OAI.NumberTheory.BSD.Diag

open ShaFiniteness Stage Stage.Obj

variable {C : Stage} [C.Tensor] {ι : Type*} {α : ι → Type*} [∀ i, Finite (α i)]
    {X : ι → C.Obj} {p : ∀ i, α i → (X i ⟶ₒ X i)} (hp : ∀ i, Diag (p i))

include hp

/-- N-ary tensor product of complete orthogonal decompositions. -/
theorem tensor [Finite ι] :
    Diag (fun a : ∀ i, α i => Hom.tensor fun i => p i (a i)) := by
  classical
  apply of_orth
  · intro a b h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine (Hom.tensor_comp_tensor ..).trans ?_
    exact Hom.tensor_zero i ((hp i).orth hi)
  · let := Fintype.ofFinite ι
    let : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
    rw [finsum_eq_sum_of_fintype, ← Hom.tensor_sum]
    simp_rw [(hp _).sum_univ]
    exact tensor_id _

section
variable [Fintype ι]

theorem tensor_int (w : ∀ i, α i → ℤ) :
    Hom.tensor (fun i => (hp i).int (w i)) =
      (tensor hp).int fun a => ∏ i, w i (a i) := by
  classical
  let : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  simp_rw [int_eq, finsum_eq_sum_of_fintype, Hom.tensor_sum]
  exact Finset.sum_congr rfl (fun a _ => Hom.tensor_zsmul (fun i => w i (a i)) _)

theorem tensor_sign (w : ∀ i, α i → ℤˣ) :
    Hom.tensor (fun i => (hp i).sign (w i)) =
      (tensor hp).sign fun a => ∏ i, w i (a i) := by
  simp_rw [sign, tensor_int]
  exact congrArg _ (funext fun a => (map_prod (Units.coeHom ℤ) _ _).symm)

end

theorem tensor_mask [Finite ι] (s : ∀ i, Set (α i)) :
    Hom.tensor (fun i => (hp i).mask (s i)) =
      (tensor hp).mask {a | ∀ i, a i ∈ s i} := by
  classical
  let := Fintype.ofFinite ι
  simp_rw [mask, tensor_int]
  refine congrArg _ (funext fun a => ?_)
  by_cases h : ∀ i, a i ∈ s i
  · simp [h]
  have hn : a ∉ {a | ∀ i, a i ∈ s i} := h
  rw [Set.indicator_of_notMem hn]
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

end OAI.NumberTheory.BSD.Diag
