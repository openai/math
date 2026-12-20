module

public import OAI.NumberTheory.BSD.C14.Register.UnionAPI
public import OAI.NumberTheory.BSD.C03.Tensor

/-!
# Realizing structural isomorphisms integrally
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor]

namespace AC.Bundle
variable {ι : Type*} [DecidableEq ι] {S T U : Finset ι}

/-- Merge tensors on disjoint supports. -/
def tensorUnion (X : ι → A.Bundle) (d : Disjoint S T) (h : S ∪ T = U) :
    tensor (fun i : S => X i) ⊗ᵦ tensor (fun i : T => X i)
      ≅ᵦ tensor (fun i : U => X i) where
  obj := Obj.tensorUnion (fun i => (X i).obj) d h
  fiber := Obj.tensorUnion (fun i => (X i).fiber) d h
  comm := AddFun.Link.rel_tensorUnion (fun i => (X i).link) d h

@[simp] theorem tensorUnion_obj (X : ι → A.Bundle) (d : Disjoint S T) (h : S ∪ T = U) :
    (tensorUnion X d h).obj = Obj.tensorUnion (fun i => (X i).obj) d h := rfl

@[simp] theorem tensorUnion_fiber (X : ι → A.Bundle) (d : Disjoint S T) (h : S ∪ T = U) :
    (tensorUnion X d h).fiber = Obj.tensorUnion (fun i => (X i).fiber) d h := rfl

end AC.Bundle

end OAI.NumberTheory.BSD
