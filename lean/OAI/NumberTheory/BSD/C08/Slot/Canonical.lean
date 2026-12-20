module

public import OAI.NumberTheory.BSD.C08.Slot.Rewire

/-!
# Wire identities for canonical n-ary isomorphisms

Particular cases of the path rule (`Slot.holds_path`,
`Slot.holds_single_symm`).

As in `Slot.Pair`, `simp` follows individual wires. The forward
lemmas typically have the form

```
(iso (Obj.tensorFoo X)).comp (single X idx) = ...
```

where `idx` is the relevant pattern. To simplify terms with a generic
index, first do cases on it. Some patterns, e.g. `e i` for
`tensorEquiv`'s inverse, will need manual rewriting.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
open BSD.Cat

variable {C : Stage} [C.Tensor] [Core C] {A : C.Obj}
variable {ι κ : Type*} [Finite ι] [Finite κ] {n : ℕ}
variable {β : ι → Type*} [∀ i, Finite (β i)]

section
variable (X : ι ⊕ κ → C.Obj) (i : ι)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem iso_tensorSum_symm_comp_inl :
    (iso (Obj.tensorSum X).symm).comp ((left _ _).comp (single (fun i : ι => X (.inl i)) i)) =
    single X (.inl i) := by
  have h := holds_single_symm X (Form.tensorSum ι κ)
  simp only [holds_tens, holds_tensor, holds_var] at h
  rw [← comp_assoc]
  exact h.1 i

@[simp] theorem iso_tensorSum_symm_comp_inl_assoc (q : Slot A (X (.inl i))) :
    (iso (Obj.tensorSum X).symm).comp
      ((left _ _).comp ((single (fun i : ι => X (.inl i)) i).comp q)) =
    (single X (.inl i)).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSum_symm_comp_inl X i)

@[simp] theorem iso_tensorSum_comp_single_inl :
    (iso (Obj.tensorSum X)).comp (single X (.inl i)) =
    (left _ _).comp (single (fun i : ι => X (.inl i)) i) := by
  rw [← iso_tensorSum_symm_comp_inl X i, iso_comp_symm_assoc]

@[simp] theorem iso_tensorSum_comp_single_inl_assoc (q : Slot A (X (.inl i))) :
    (iso (Obj.tensorSum X)).comp ((single X (.inl i)).comp q) =
    (left _ _).comp ((single (fun i : ι => X (.inl i)) i).comp q) := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSum_comp_single_inl X i)

end

section
variable (X : ι ⊕ κ → C.Obj) (i : κ)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem iso_tensorSum_symm_comp_inr :
    (iso (Obj.tensorSum X).symm).comp ((right _ _).comp (single (fun i : κ => X (.inr i)) i)) =
    single X (.inr i) := by
  have h := holds_single_symm X (Form.tensorSum ι κ)
  simp only [holds_tens, holds_tensor, holds_var] at h
  rw [← comp_assoc]
  exact h.2 i

@[simp] theorem iso_tensorSum_symm_comp_inr_assoc (q : Slot A (X (.inr i))) :
    (iso (Obj.tensorSum X).symm).comp
      ((right _ _).comp ((single (fun i : κ => X (.inr i)) i).comp q)) =
    (single X (.inr i)).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSum_symm_comp_inr X i)

@[simp] theorem iso_tensorSum_comp_single_inr :
    (iso (Obj.tensorSum X)).comp (single X (.inr i)) =
    (right _ _).comp (single (fun i : κ => X (.inr i)) i) := by
  rw [← iso_tensorSum_symm_comp_inr X i, iso_comp_symm_assoc]

@[simp] theorem iso_tensorSum_comp_single_inr_assoc (q : Slot A (X (.inr i))) :
    (iso (Obj.tensorSum X)).comp ((single X (.inr i)).comp q) =
    (right _ _).comp ((single (fun i : κ => X (.inr i)) i).comp q) := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSum_comp_single_inr X i)

end

section
variable (X : Option ι → C.Obj)

@[simp] theorem iso_tensorOption_symm_comp_none :
    (iso (Obj.tensorOption X).symm).comp (left _ _) = single X none := by
  have h := holds_single_symm X (Form.tensorOption ι)
  simp only [holds_tens, holds_var] at h
  exact h.1

@[simp] theorem iso_tensorOption_symm_comp_none_assoc (q : Slot A (X none)) :
    (iso (Obj.tensorOption X).symm).comp ((left _ _).comp q) = (single X none).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorOption_symm_comp_none X)

@[simp] theorem iso_tensorOption_comp_single_none :
    (iso (Obj.tensorOption X)).comp (single X none) = left _ _ := by
  rw [← iso_tensorOption_symm_comp_none X, iso_comp_symm_assoc]

@[simp] theorem iso_tensorOption_comp_single_none_assoc (q : Slot A (X none)) :
    (iso (Obj.tensorOption X)).comp ((single X none).comp q) = (left _ _).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorOption_comp_single_none X)

end

section
variable (X : Option ι → C.Obj) (i : ι)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem iso_tensorOption_symm_comp_some :
    (iso (Obj.tensorOption X).symm).comp ((right _ _).comp (single (fun i : ι => X (some i)) i)) =
    single X (some i) := by
  have h := holds_single_symm X (Form.tensorOption ι)
  simp only [holds_tens, holds_tensor, holds_var] at h
  rw [← comp_assoc]
  exact h.2 i

@[simp] theorem iso_tensorOption_symm_comp_some_assoc (q : Slot A (X (some i))) :
    (iso (Obj.tensorOption X).symm).comp
      ((right _ _).comp ((single (fun i : ι => X (some i)) i).comp q)) =
    (single X (some i)).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorOption_symm_comp_some X i)

@[simp] theorem iso_tensorOption_comp_single_some :
    (iso (Obj.tensorOption X)).comp (single X (some i)) =
    (right _ _).comp (single (fun i : ι => X (some i)) i) := by
  rw [← iso_tensorOption_symm_comp_some X i, iso_comp_symm_assoc]

@[simp] theorem iso_tensorOption_comp_single_some_assoc (q : Slot A (X (some i))) :
    (iso (Obj.tensorOption X)).comp ((single X (some i)).comp q) =
    (right _ _).comp ((single (fun i : ι => X (some i)) i).comp q) := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorOption_comp_single_some X i)

end

section
variable (X : Bool → C.Obj)

@[simp] theorem iso_tensorBool_symm_comp_false :
    (iso (Obj.tensorBool X).symm).comp (left _ _) = single X false := by
  have h := holds_single_symm X Form.tensorBool
  simp only [holds_tens, holds_var] at h
  exact h.1

@[simp] theorem iso_tensorBool_symm_comp_false_assoc (q : Slot A (X false)) :
    (iso (Obj.tensorBool X).symm).comp ((left _ _).comp q) = (single X false).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorBool_symm_comp_false X)

@[simp] theorem iso_tensorBool_comp_single_false :
    (iso (Obj.tensorBool X)).comp (single X false) = left _ _ := by
  rw [← iso_tensorBool_symm_comp_false X, iso_comp_symm_assoc]

@[simp] theorem iso_tensorBool_comp_single_false_assoc (q : Slot A (X false)) :
    (iso (Obj.tensorBool X)).comp ((single X false).comp q) = (left _ _).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorBool_comp_single_false X)

end

section
variable (X : Bool → C.Obj)

@[simp] theorem iso_tensorBool_symm_comp_true :
    (iso (Obj.tensorBool X).symm).comp (right _ _) = single X true := by
  have h := holds_single_symm X Form.tensorBool
  simp only [holds_tens, holds_var] at h
  exact h.2

@[simp] theorem iso_tensorBool_symm_comp_true_assoc (q : Slot A (X true)) :
    (iso (Obj.tensorBool X).symm).comp ((right _ _).comp q) = (single X true).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorBool_symm_comp_true X)

@[simp] theorem iso_tensorBool_comp_single_true :
    (iso (Obj.tensorBool X)).comp (single X true) = right _ _ := by
  rw [← iso_tensorBool_symm_comp_true X, iso_comp_symm_assoc]

@[simp] theorem iso_tensorBool_comp_single_true_assoc (q : Slot A (X true)) :
    (iso (Obj.tensorBool X)).comp ((single X true).comp q) = (right _ _).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorBool_comp_single_true X)

end

section
variable (X : Fin 2 → C.Obj)

@[simp] theorem iso_tensorFinTwo_symm_comp_zero :
    (iso (Obj.tensorFinTwo X).symm).comp (left _ _) = single X 0 := by
  have h := holds_single_symm X Form.tensorFinTwo
  simp only [holds_tens, holds_var] at h
  exact h.1

@[simp] theorem iso_tensorFinTwo_symm_comp_zero_assoc (q : Slot A (X 0)) :
    (iso (Obj.tensorFinTwo X).symm).comp ((left _ _).comp q) = (single X 0).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorFinTwo_symm_comp_zero X)

@[simp] theorem iso_tensorFinTwo_comp_single_zero :
    (iso (Obj.tensorFinTwo X)).comp (single X 0) = left _ _ := by
  rw [← iso_tensorFinTwo_symm_comp_zero X, iso_comp_symm_assoc]

@[simp] theorem iso_tensorFinTwo_comp_single_zero_assoc (q : Slot A (X 0)) :
    (iso (Obj.tensorFinTwo X)).comp ((single X 0).comp q) = (left _ _).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorFinTwo_comp_single_zero X)

end

section
variable (X : Fin 2 → C.Obj)

@[simp] theorem iso_tensorFinTwo_symm_comp_one :
    (iso (Obj.tensorFinTwo X).symm).comp (right _ _) = single X 1 := by
  have h := holds_single_symm X Form.tensorFinTwo
  simp only [holds_tens, holds_var] at h
  exact h.2

@[simp] theorem iso_tensorFinTwo_symm_comp_one_assoc (q : Slot A (X 1)) :
    (iso (Obj.tensorFinTwo X).symm).comp ((right _ _).comp q) = (single X 1).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorFinTwo_symm_comp_one X)

@[simp] theorem iso_tensorFinTwo_comp_single_one :
    (iso (Obj.tensorFinTwo X)).comp (single X 1) = right _ _ := by
  rw [← iso_tensorFinTwo_symm_comp_one X, iso_comp_symm_assoc]

@[simp] theorem iso_tensorFinTwo_comp_single_one_assoc (q : Slot A (X 1)) :
    (iso (Obj.tensorFinTwo X)).comp ((single X 1).comp q) = (right _ _).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorFinTwo_comp_single_one X)

end

section
variable (X : Fin (n+1) → C.Obj)

@[simp] theorem iso_tensorFinSucc_symm_comp_zero :
    (iso (Obj.tensorFinSucc X).symm).comp (left _ _) = single X 0 := by
  have h := holds_single_symm X (Form.tensorFinSucc n)
  simp only [holds_tens, holds_var] at h
  exact h.1

@[simp] theorem iso_tensorFinSucc_symm_comp_zero_assoc (q : Slot A (X 0)) :
    (iso (Obj.tensorFinSucc X).symm).comp ((left _ _).comp q) = (single X 0).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorFinSucc_symm_comp_zero X)

@[simp] theorem iso_tensorFinSucc_comp_single_zero :
    (iso (Obj.tensorFinSucc X)).comp (single X 0) = left _ _ := by
  rw [← iso_tensorFinSucc_symm_comp_zero X, iso_comp_symm_assoc]

@[simp] theorem iso_tensorFinSucc_comp_single_zero_assoc (q : Slot A (X 0)) :
    (iso (Obj.tensorFinSucc X)).comp ((single X 0).comp q) = (left _ _).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorFinSucc_comp_single_zero X)

end

section
variable (X : Fin (n+1) → C.Obj) (i : Fin n)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem iso_tensorFinSucc_symm_comp_succ :
    (iso (Obj.tensorFinSucc X).symm).comp
      ((right _ _).comp (single (fun i : Fin n => X i.succ) i)) =
    single X i.succ := by
  have h := holds_single_symm X (Form.tensorFinSucc n)
  simp only [holds_tens, holds_tensor, holds_var] at h
  rw [← comp_assoc]
  exact h.2 i

@[simp] theorem iso_tensorFinSucc_symm_comp_succ_assoc (q : Slot A (X i.succ)) :
    (iso (Obj.tensorFinSucc X).symm).comp
      ((right _ _).comp ((single (fun i : Fin n => X i.succ) i).comp q)) =
    (single X i.succ).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorFinSucc_symm_comp_succ X i)

@[simp] theorem iso_tensorFinSucc_comp_single_succ :
    (iso (Obj.tensorFinSucc X)).comp (single X i.succ) =
    (right _ _).comp (single (fun i : Fin n => X i.succ) i) := by
  rw [← iso_tensorFinSucc_symm_comp_succ X i, iso_comp_symm_assoc]

@[simp] theorem iso_tensorFinSucc_comp_single_succ_assoc (q : Slot A (X i.succ)) :
    (iso (Obj.tensorFinSucc X)).comp ((single X i.succ).comp q) =
    (right _ _).comp ((single (fun i : Fin n => X i.succ) i).comp q) := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorFinSucc_comp_single_succ X i)

end

section
variable (i₀ : ι) (X : ι → C.Obj)

@[simp] theorem iso_tensorSplit_symm_comp_self :
    (iso (Obj.tensorSplit i₀ X).symm).comp (left _ _) = single X i₀ := by
  have h := holds_single_symm X (Form.tensorSplit ι i₀)
  simp only [holds_tens, holds_var] at h
  exact h.1

@[simp] theorem iso_tensorSplit_symm_comp_self_assoc (q : Slot A (X i₀)) :
    (iso (Obj.tensorSplit i₀ X).symm).comp ((left _ _).comp q) = (single X i₀).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSplit_symm_comp_self i₀ X)

@[simp] theorem iso_tensorSplit_comp_single_self :
    (iso (Obj.tensorSplit i₀ X)).comp (single X i₀) = left _ _ := by
  rw [← iso_tensorSplit_symm_comp_self i₀ X, iso_comp_symm_assoc]

@[simp] theorem iso_tensorSplit_comp_single_self_assoc (q : Slot A (X i₀)) :
    (iso (Obj.tensorSplit i₀ X)).comp ((single X i₀).comp q) = (left _ _).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSplit_comp_single_self i₀ X)

end

section
variable (i₀ : ι) (X : ι → C.Obj) (i : {i // i ≠ i₀})

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem iso_tensorSplit_symm_comp_ne :
    (iso (Obj.tensorSplit i₀ X).symm).comp
      ((right _ _).comp (single (fun i : {i // i ≠ i₀} => X i.val) i)) =
    single X i.val := by
  have h := holds_single_symm X (Form.tensorSplit ι i₀)
  simp only [holds_tens, holds_tensor, holds_var] at h
  rw [← comp_assoc]
  exact h.2 i

@[simp] theorem iso_tensorSplit_symm_comp_ne_assoc (q : Slot A (X i.val)) :
    (iso (Obj.tensorSplit i₀ X).symm).comp
      ((right _ _).comp ((single (fun i : {i // i ≠ i₀} => X i.val) i).comp q)) =
    (single X i.val).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSplit_symm_comp_ne i₀ X i)

@[simp] theorem iso_tensorSplit_comp_single_ne :
    (iso (Obj.tensorSplit i₀ X)).comp (single X i.val) =
    (right _ _).comp (single (fun i : {i // i ≠ i₀} => X i.val) i) := by
  rw [← iso_tensorSplit_symm_comp_ne i₀ X i, iso_comp_symm_assoc]

@[simp] theorem iso_tensorSplit_comp_single_ne_assoc (q : Slot A (X i.val)) :
    (iso (Obj.tensorSplit i₀ X)).comp ((single X i.val).comp q) =
    (right _ _).comp ((single (fun i : {i // i ≠ i₀} => X i.val) i).comp q) := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSplit_comp_single_ne i₀ X i)

end

section
variable (p : ι → Prop) (X : ι → C.Obj) (i : {i // p i})

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem iso_tensorSubtype_symm_comp_pos :
    (iso (Obj.tensorSubtype p X).symm).comp
      ((left _ _).comp (single (fun i : {i // p i} => X i.val) i)) =
    single X i.val := by
  have h := holds_single_symm X (Form.tensorSubtype ι p)
  simp only [holds_tens, holds_tensor, holds_var] at h
  rw [← comp_assoc]
  exact h.1 i

@[simp] theorem iso_tensorSubtype_symm_comp_pos_assoc (q : Slot A (X i.val)) :
    (iso (Obj.tensorSubtype p X).symm).comp
      ((left _ _).comp ((single (fun i : {i // p i} => X i.val) i).comp q)) =
    (single X i.val).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSubtype_symm_comp_pos p X i)

@[simp] theorem iso_tensorSubtype_comp_single_pos :
    (iso (Obj.tensorSubtype p X)).comp (single X i.val) =
    (left _ _).comp (single (fun i : {i // p i} => X i.val) i) := by
  rw [← iso_tensorSubtype_symm_comp_pos p X i, iso_comp_symm_assoc]

@[simp] theorem iso_tensorSubtype_comp_single_pos_assoc (q : Slot A (X i.val)) :
    (iso (Obj.tensorSubtype p X)).comp ((single X i.val).comp q) =
    (left _ _).comp ((single (fun i : {i // p i} => X i.val) i).comp q) := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSubtype_comp_single_pos p X i)

end

section
variable (p : ι → Prop) (X : ι → C.Obj) (i : {i // ¬p i})

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem iso_tensorSubtype_symm_comp_neg :
    (iso (Obj.tensorSubtype p X).symm).comp
      ((right _ _).comp (single (fun i : {i // ¬p i} => X i.val) i)) =
    single X i.val := by
  have h := holds_single_symm X (Form.tensorSubtype ι p)
  simp only [holds_tens, holds_tensor, holds_var] at h
  rw [← comp_assoc]
  exact h.2 i

@[simp] theorem iso_tensorSubtype_symm_comp_neg_assoc (q : Slot A (X i.val)) :
    (iso (Obj.tensorSubtype p X).symm).comp
      ((right _ _).comp ((single (fun i : {i // ¬p i} => X i.val) i).comp q)) =
    (single X i.val).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSubtype_symm_comp_neg p X i)

@[simp] theorem iso_tensorSubtype_comp_single_neg :
    (iso (Obj.tensorSubtype p X)).comp (single X i.val) =
    (right _ _).comp (single (fun i : {i // ¬p i} => X i.val) i) := by
  rw [← iso_tensorSubtype_symm_comp_neg p X i, iso_comp_symm_assoc]

@[simp] theorem iso_tensorSubtype_comp_single_neg_assoc (q : Slot A (X i.val)) :
    (iso (Obj.tensorSubtype p X)).comp ((single X i.val).comp q) =
    (right _ _).comp ((single (fun i : {i // ¬p i} => X i.val) i).comp q) := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSubtype_comp_single_neg p X i)

end

section
variable (X : ι × κ → C.Obj) (i : ι) (j : κ)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem iso_tensorProd_symm_comp :
    (iso (Obj.tensorProd X).symm).comp
      ((single (fun i => Obj.tensor fun j => X (i,j)) i).comp (single (fun j => X (i,j)) j)) =
    single X (i,j) := by
  have h := holds_single_symm X (Form.tensorProd ι κ)
  simp only [holds_tensor, holds_var] at h
  rw [← comp_assoc]
  exact h i j

@[simp] theorem iso_tensorProd_symm_comp_assoc (q : Slot A (X (i,j))) :
    (iso (Obj.tensorProd X).symm).comp
      ((single (fun i => Obj.tensor fun j => X (i,j)) i).comp
        ((single (fun j => X (i,j)) j).comp q)) =
    (single X (i,j)).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorProd_symm_comp X i j)

@[simp] theorem iso_tensorProd_comp_single :
    (iso (Obj.tensorProd X)).comp (single X (i,j)) =
    (single (fun i => Obj.tensor fun j => X (i,j)) i).comp (single (fun j => X (i,j)) j) := by
  rw [← iso_tensorProd_symm_comp X i j, iso_comp_symm_assoc]

@[simp] theorem iso_tensorProd_comp_single_assoc (q : Slot A (X (i,j))) :
    (iso (Obj.tensorProd X)).comp ((single X (i,j)).comp q) =
    (single (fun i => Obj.tensor fun j => X (i,j)) i).comp
      ((single (fun j => X (i,j)) j).comp q) := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorProd_comp_single X i j)

end

section
variable (X : Sigma β → C.Obj) (i : ι) (j : β i)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem iso_tensorSigma_symm_comp :
    (iso (Obj.tensorSigma X).symm).comp
      ((single (fun i => Obj.tensor fun j => X ⟨i,j⟩) i).comp (single (fun j => X ⟨i,j⟩) j)) =
    single X ⟨i,j⟩ := by
  have h := holds_single_symm X (Form.tensorSigma ι β)
  simp only [holds_tensor, holds_var] at h
  rw [← comp_assoc]
  exact h i j

@[simp] theorem iso_tensorSigma_symm_comp_assoc (q : Slot A (X ⟨i,j⟩)) :
    (iso (Obj.tensorSigma X).symm).comp
      ((single (fun i => Obj.tensor fun j => X ⟨i,j⟩) i).comp
        ((single (fun j => X ⟨i,j⟩) j).comp q)) =
    (single X ⟨i,j⟩).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSigma_symm_comp X i j)

@[simp] theorem iso_tensorSigma_comp_single :
    (iso (Obj.tensorSigma X)).comp (single X ⟨i,j⟩) =
    (single (fun i => Obj.tensor fun j => X ⟨i,j⟩) i).comp (single (fun j => X ⟨i,j⟩) j) := by
  rw [← iso_tensorSigma_symm_comp X i j, iso_comp_symm_assoc]

@[simp] theorem iso_tensorSigma_comp_single_assoc (q : Slot A (X ⟨i,j⟩)) :
    (iso (Obj.tensorSigma X)).comp ((single X ⟨i,j⟩).comp q) =
    (single (fun i => Obj.tensor fun j => X ⟨i,j⟩) i).comp
      ((single (fun j => X ⟨i,j⟩) j).comp q) := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorSigma_comp_single X i j)

end

@[simp] theorem iso_tensorOne_symm [Unique ι] (X : ι → C.Obj) :
    iso (Obj.tensorOne X).symm = single X default :=
  holds_single_symm X (Form.tensorOne ι)

@[simp] theorem iso_tensorOne_comp_single [Unique ι] (X : ι → C.Obj) :
    (iso (Obj.tensorOne X)).comp (single X default) = id _ := by
  rw [← iso_tensorOne_symm, iso_comp_symm]

@[simp] theorem iso_tensorOne_comp_single_assoc [Unique ι] (X : ι → C.Obj)
    (q : Slot A (X default)) :
    (iso (Obj.tensorOne X)).comp ((single X default).comp q) = q := by
  rw [← iso_tensorOne_symm, iso_comp_symm_assoc]

section
variable (e : ι ≃ κ) (X : κ → C.Obj) (i : ι)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem iso_tensorEquiv_comp_single :
    (iso (Obj.tensorEquiv e X)).comp (single (fun i => X (e i)) i) = single X (e i) := by
  have h := wires_path X (Form.tensorEquiv ι κ e) (single X)
  simp only [holds_tensor, holds_var] at h
  dsimp only [realize_tensor, realize_var] at h
  exact h.mpr (fun i => id_comp _) i

@[simp] theorem iso_tensorEquiv_comp_single_assoc (q : Slot A (X (e i))) :
    (iso (Obj.tensorEquiv e X)).comp ((single (fun i => X (e i)) i).comp q) =
    (single X (e i)).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorEquiv_comp_single e X i)

@[simp] theorem iso_tensorEquiv_symm_comp_single :
    (iso (Obj.tensorEquiv e X).symm).comp (single X (e i)) = single (fun i => X (e i)) i := by
  rw [← iso_tensorEquiv_comp_single e X i, iso_symm_comp_assoc]

@[simp] theorem iso_tensorEquiv_symm_comp_single_assoc (q : Slot A (X (e i))) :
    (iso (Obj.tensorEquiv e X).symm).comp ((single X (e i)).comp q) =
    (single (fun i => X (e i)) i).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorEquiv_symm_comp_single e X i)

end

section
variable (X Y : ι → C.Obj) (i : ι)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem iso_tensorTens_comp_single :
    (iso (Obj.tensorTens X Y)).comp (single (fun i => X i ⊗ₒ Y i) i) =
    (single X i).tens (single Y i) := by
  have h := wires_path (Sum.elim X Y) (Form.tensorTens ι)
    (sum (fun i => (left (Obj.tensor X) (Obj.tensor Y)).comp (single X i))
         (fun i => (right (Obj.tensor X) (Obj.tensor Y)).comp (single Y i)))
  simp only [holds_tens, holds_tensor, holds_var, sum_inl, sum_inr] at h
  dsimp only [realize_tens, realize_tensor, realize_var, Sum.elim_inl, Sum.elim_inr] at h
  obtain ⟨h₁,h₂⟩ := h.mpr (by simp) i
  apply ext_lr
  · rw [tens_comp_left]
    exact h₁
  · rw [tens_comp_right]
    exact h₂

@[simp] theorem iso_tensorTens_comp_single_assoc (q : Slot A (X i ⊗ₒ Y i)) :
    (iso (Obj.tensorTens X Y)).comp ((single (fun i => X i ⊗ₒ Y i) i).comp q) =
    ((single X i).tens (single Y i)).comp q := by
  simpa only [comp_assoc] using
    congrArg (fun p => p.comp q) (iso_tensorTens_comp_single X Y i)

@[simp] theorem iso_tensorTens_symm_comp_left :
    (iso (Obj.tensorTens X Y).symm).comp (left _ _) =
      tensor (fun i => left (X i) (Y i)) := by
  apply iso_comp_injective (Obj.tensorTens X Y)
  apply ext_single
  simp

@[simp] theorem iso_tensorTens_symm_comp_left_assoc (p : Slot A (Obj.tensor X)) :
    (iso (Obj.tensorTens X Y).symm).comp ((left _ _).comp p) =
      (tensor (fun i => left (X i) (Y i))).comp p := by
  rw [← comp_assoc, iso_tensorTens_symm_comp_left]

@[simp] theorem iso_tensorTens_symm_comp_right :
    (iso (Obj.tensorTens X Y).symm).comp (right _ _) =
      tensor (fun i => right (X i) (Y i)) := by
  apply iso_comp_injective (Obj.tensorTens X Y)
  apply ext_single
  simp

@[simp] theorem iso_tensorTens_symm_comp_right_assoc (p : Slot A (Obj.tensor Y)) :
    (iso (Obj.tensorTens X Y).symm).comp ((right _ _).comp p) =
      (tensor (fun i => right (X i) (Y i))).comp p := by
  rw [← comp_assoc, iso_tensorTens_symm_comp_right]

end

/-! ## Standard spectators -/

theorem single_eq (X : ι → C.Obj) (i : ι) :
    single X i = of (Obj.tensorSplit i X).symm := by
  rw [← iso_comp_left]
  exact (iso_tensorSplit_symm_comp_self i X).symm

theorem backed_single (X : ι → C.Obj) (i : ι) :
    (single X i).Backed (Obj.tensor fun j : {j // j ≠ i} => X j) := by
  rw [single_eq]
  exact backed_of _

/-- Isomorphism backing `inject`, using the tensor over the complementary
set of indices as spectator. -/
def injectIso (X : ι → C.Obj) (e : κ ↪ ι) :
    Obj.tensor (fun i => X (e i)) ⊗ₒ Obj.tensor (fun j : {j // j ∉ Set.range e} => X j) ≅ₒ
      Obj.tensor X :=
  ((Obj.tensorEquiv (Equiv.ofInjective e e.injective) (fun j => X j.val)).tens (.refl _)).trans
    (Obj.tensorSubtype (fun j => j ∈ Set.range e) X).symm

theorem inject_eq (X : ι → C.Obj) (e : κ ↪ ι) :
    inject X e = of (injectIso X e) := by
  rw [← iso_comp_left]
  apply ext_single
  intro i
  rw [inject_comp_single, comp_assoc]
  let p := fun j => j ∈ Set.range e
  let f : κ ≃ {j // p j} := Equiv.ofInjective e e.injective
  change single X (f i).val =
    (iso (((Obj.tensorEquiv f (fun j => X j.val)).tens (.refl _)).trans
      (Obj.tensorSubtype p X).symm)).comp
        ((left _ _).comp (single (fun j => X (f j).val) i))
  simp

theorem backed_inject (X : ι → C.Obj) (e : κ ↪ ι) :
    (inject X e).Backed (Obj.tensor fun j : {j // j ∉ Set.range e} => X j) := by
  rw [inject_eq]
  exact backed_of _

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
