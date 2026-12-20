module

public import OAI.NumberTheory.BSD.C14.Register.Union
public import OAI.NumberTheory.BSD.Cat.NaryLink
import OAI.NumberTheory.BSD.Cat.Link

/-!
# Naturality for tensor union
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.BSD

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

variable {C D : Stage} [C.Tensor] [D.Tensor]
variable {ι : Type*} [DecidableEq ι] {S T U : Finset ι}

namespace Obj
variable {X Y : ι → C.Obj}

theorem tensorUnion_sq' (d : Disjoint S T) (h : S ∪ T = U)
    (f : ∀ i : U, X i ⟶ₒ Y i) :
    Sq (tensorUnion X d h).hom (tensorUnion Y d h).hom
      (Hom.tensor (fun i => f (unionEquiv d h (.inl i))) ⊗ₕ
        Hom.tensor (fun i => f (unionEquiv d h (.inr i))))
      (Hom.tensor f) := by
  rw [tensorUnion, tensorUnion, Iso.trans_hom, Iso.trans_hom]
  exact (tensorSum_sq (fun i => f (unionEquiv d h i))).vinv.vert (tensorEquiv_sq _ f)

theorem tensorUnion_sq (f : ∀ i, X i ⟶ₒ Y i)
    (d : Disjoint S T) (h : S ∪ T = U) :
    Sq (tensorUnion X d h).hom (tensorUnion Y d h).hom
      (Hom.tensor (fun i : S => f i) ⊗ₕ Hom.tensor (fun i : T => f i))
      (Hom.tensor (fun i : U => f i)) :=
  tensorUnion_sq' d h (fun i => f i)

end Obj

namespace AddFun.Link
variable {F : C.AddFun D} [F.Monoidal] {X : ι → C.Obj} {x : ι → D.Obj}

theorem rel_tensorUnion' (d : Disjoint S T) (h : S ∪ T = U)
    (a : ∀ i : U, F.Link (X i) (x i)) :
    relIso
      (Link.tens (Link.tensor fun i => a (unionEquiv d h (.inl i)))
        (Link.tensor fun i => a (unionEquiv d h (.inr i))))
      (Link.tensor a)
      (tensorUnion X d h) (tensorUnion x d h) := by
  rw [tensorUnion, tensorUnion]
  exact (rel_tensorSum (fun i => a (unionEquiv d h i))).symm.trans (rel_tensorEquiv _ a)

@[xfer] theorem rel_tensorUnion (a : ∀ i, F.Link (X i) (x i))
    (d : Disjoint S T) (h : S ∪ T = U) :
    relIso
      (Link.tens (Link.tensor fun i : S => a i) (Link.tensor fun i : T => a i))
      (Link.tensor fun i : U => a i)
      (tensorUnion X d h) (tensorUnion x d h) :=
  rel_tensorUnion' d h (fun i => a i)

end AddFun.Link
end OAI.NumberTheory.ShaFiniteness.Stage
