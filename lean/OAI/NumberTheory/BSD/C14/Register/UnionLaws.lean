module

public import OAI.NumberTheory.BSD.C14.Register.Union
import OAI.NumberTheory.BSD.C14.Register.UnionPt

/-!
# Associativity, commutativity, unit for tensor union

Ordinary symmetric monoidal coherence; we use the pure-points technique.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor]
variable {ι : Type*} [DecidableEq ι]
  {S T U ST TU V : Finset ι}

local infixr:80 " ⊗ᵢ " => Iso.tens
local infixr:70 " ≪≫ₒ " => Iso.trans

variable (X : ι → C.Obj)

theorem tensorUnion_assoc
    (d : Disjoint S T) (h : S ∪ T = ST)
    (e : Disjoint T U) (k : T ∪ U = TU)
    (d' : Disjoint ST U) (h' : ST ∪ U = V)
    (e' : Disjoint S TU) (k' : S ∪ TU = V) :
    tensorUnion X d h ⊗ᵢ Iso.refl _ ≪≫ₒ tensorUnion X d' h' =
      assoc _ _ _ ≪≫ₒ Iso.refl _ ⊗ᵢ tensorUnion X e k ≪≫ₒ tensorUnion X e' k' := by
  apply Iso.ext_symm_tensor_pt; intro x; simp

theorem tensorUnion_braid (d : Disjoint S T) (h : S ∪ T = U) (k : T ∪ S = U) :
    tensorUnion X d h = braid _ _ ≪≫ₒ tensorUnion X d.symm k := by
  apply Iso.ext_symm_tensor_pt; intro x; simp

theorem tensorUnion_empty_left (S : Finset ι) :
    (tensorEmpty (fun i : (∅ : Finset ι) => X i)).symm ⊗ᵢ Iso.refl _ ≪≫ₒ
        tensorUnion X (Finset.disjoint_empty_left S) (Finset.empty_union S) =
      unitLeft _ := by
  apply Iso.ext_symm_tensor_pt; intro x; simp

theorem tensorUnion_empty_right (S : Finset ι) :
    Iso.refl _ ⊗ᵢ (tensorEmpty (fun i : (∅ : Finset ι) => X i)).symm ≪≫ₒ
        tensorUnion X (Finset.disjoint_empty_right S) (Finset.union_empty S) =
      unitRight _ := by
  apply Iso.ext_symm_tensor_pt; intro x; simp

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
