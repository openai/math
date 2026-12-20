module

public import OAI.NumberTheory.BSD.Cat.Nary

/-!
# Tensor on a disjoint union of supports
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

variable {ι : Type*} [DecidableEq ι] {S T U : Finset ι}

/-- Summand permutation for a disjoint union of finite supports, also
allowing an equality `S ∪ T = U` so as to fix the output type. -/
def unionEquiv (d : Disjoint S T) (h : S ∪ T = U) : S ⊕ T ≃ U :=
  (Equiv.Finset.union S T d).trans (Set.equivOfEq (congrArg (fun s : Finset ι => (s : Set ι)) h))

@[simp] theorem unionEquiv_inl (d : Disjoint S T) (h : S ∪ T = U) (i : S) :
    (unionEquiv d h (.inl i) : ι) = i := rfl
@[simp] theorem unionEquiv_inr (d : Disjoint S T) (h : S ∪ T = U) (i : T) :
    (unionEquiv d h (.inr i) : ι) = i := rfl

end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open BSD

variable {C : Stage} [C.Tensor] {ι : Type*} [DecidableEq ι] {S T U : Finset ι}

/-- Merge tensors on disjoint supports. -/
def tensorUnion (X : ι → C.Obj) (d : Disjoint S T) (h : S ∪ T = U) :
    tensor (fun i : S => X i) ⊗ₒ tensor (fun i : T => X i)
      ≅ₒ tensor (fun i : U => X i) :=
  (tensorSum (fun i => X (unionEquiv d h i))).symm.trans
    (tensorEquiv (unionEquiv d h) (fun i : U => X i))

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
