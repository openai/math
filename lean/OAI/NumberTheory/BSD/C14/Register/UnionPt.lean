module

public import OAI.NumberTheory.BSD.C14.Register.Union
public import OAI.NumberTheory.BSD.Cat.Pt

/-! Action of tensor union on pure points. -/

public section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open BSD

variable {C : Stage} [C.Tensor] {ι : Type*}

theorem Iso.ext_symm_tensor_pt [Finite ι] {X : ι → C.Obj}
    {Z : C.Obj} {e d : Z ≅ₒ Obj.tensor X}
    (h : ∀ x, e.symm.hom.pt (TPt.tensor x) = d.symm.hom.pt (TPt.tensor x)) :
    e = d := by
  have he : e.symm = d.symm := Iso.ext_hom (Hom.tensor_pt_ext h)
  rw [← e.symm_symm, he, d.symm_symm]

private theorem merge_symm_pt {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (X : γ → C.Obj) (e : α ⊕ β ≃ γ) (x : ∀ i, (X i).TPt) :
    ((tensorSum (fun i => X (e i))).symm.trans (tensorEquiv e X)).symm.hom.pt
        (TPt.tensor x) =
      TPt.tensor (fun i => x (e (.inl i))) ⊗ᵖ TPt.tensor (fun i => x (e (.inr i))) := by
  rw [Iso.symm_trans, Iso.symm_symm, Iso.trans_pt,
    tensorEquiv_symm_pt, tensorSum_pt]

variable [DecidableEq ι] {S T U : Finset ι}
    (X : ι → C.Obj) (d : Disjoint S T) (h : S ∪ T = U)

@[simp] theorem tensorUnion_symm_pt (x : ∀ i : U, (X i).TPt) :
    (tensorUnion X d h).symm.hom.pt (TPt.tensor x) =
      TPt.tensor (fun i : S => x ⟨i, h ▸ Finset.mem_union_left _ i.property⟩) ⊗ᵖ
        TPt.tensor (fun i : T => x ⟨i, h ▸ Finset.mem_union_right _ i.property⟩) :=
  merge_symm_pt (fun i : U => X i) (unionEquiv d h) x

theorem tensorUnion_pt' (x : ∀ i : U, (X i).TPt) :
    (tensorUnion X d h).hom.pt
      (TPt.tensor (fun i : S => x ⟨i, h ▸ Finset.mem_union_left _ i.property⟩) ⊗ᵖ
        TPt.tensor (fun i : T => x ⟨i, h ▸ Finset.mem_union_right _ i.property⟩)) =
      TPt.tensor x := by
  rw [← tensorUnion_symm_pt X d h x, Iso.pt_symm_pt]

theorem tensorUnion_pt (x : ∀ i, (X i).TPt) :
    (tensorUnion X d h).hom.pt
      (TPt.tensor (fun i : S => x i) ⊗ᵖ TPt.tensor (fun i : T => x i)) =
      TPt.tensor (fun i : U => x i) :=
  tensorUnion_pt' X d h (fun i => x i)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
