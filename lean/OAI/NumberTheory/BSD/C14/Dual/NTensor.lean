module

public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs
public import OAI.NumberTheory.BSD.Cat.Nary
import OAI.NumberTheory.BSD.Cat.Grid.NCut

/-!
# N-ary dual boxes

Dualize the n-ary cut API, including forward wiring on boxes.
In particular, e.g. `dcomap_tensorSplit_tensor`. For `dmap` use
`rw [← dcomap_tensorSplit_tensor i U, Iso.dmap_dcomap]`.

Like the binary case, the dual box is unconditionally an intersection
of cylinders; with flatness it distributes over join in each variable.
Here we derive some unconditional results.
-/

public section

open OrderDual Function

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor] {ι : Type*} [Finite ι]

section
variable {X Y : ι → C.Obj}

namespace DCut

@[gcongr] theorem tensor_mono {U V : ∀ i, (X i).DCut} (h : ∀ i, U i ≤ V i) :
    tensor U ≤ tensor V :=
  Cut.crossMany_mono fun i => h i

@[gcongr] theorem crossMany_mono {U V : ∀ i, (X i).DCut} (h : ∀ i, U i ≤ V i) :
    crossMany U ≤ crossMany V :=
  Cut.tensor_mono fun i => h i

@[simp] theorem tensor_top (X : ι → C.Obj) :
    tensor (fun i => (⊤ : (X i).DCut)) = ⊤ :=
  congrArg toDual (Cut.crossMany_bot X)

@[simp] theorem crossMany_bot (X : ι → C.Obj) :
    crossMany (fun i => (⊥ : (X i).DCut)) = ⊥ :=
  congrArg toDual (Cut.tensor_top X)

variable (i : ι) {U V : ∀ i, (X i).DCut}

theorem tensor_of_bot (h : U i = ⊥) : tensor U = ⊥ :=
  congrArg toDual (Cut.crossMany_of_top (U := fun j => ofDual (U j)) i
    (congrArg ofDual h))

theorem crossMany_of_top (h : U i = ⊤) : crossMany U = ⊤ :=
  congrArg toDual (Cut.tensor_of_bot (U := fun j => ofDual (U j)) i
    (congrArg ofDual h))

theorem tensor_le_crossMany (h : U i ≤ V i) : tensor U ≤ crossMany V :=
  Cut.tensor_le_crossMany i h

variable (U V)

theorem tensor_of_isEmpty [IsEmpty ι] : tensor U = ⊤ :=
  congrArg toDual (Cut.crossMany_of_isEmpty (fun i => ofDual (U i)))

theorem crossMany_of_isEmpty [IsEmpty ι] : crossMany U = ⊥ :=
  congrArg toDual (Cut.tensor_of_isEmpty (fun i => ofDual (U i)))

theorem tensor_inf :
    tensor (fun i => U i ⊓ V i) = tensor U ⊓ tensor V :=
  congrArg toDual (Cut.crossMany_sup (fun i => ofDual (U i)) (fun i => ofDual (V i)))

theorem tensor_finset_inf {α : Type*} (s : Finset α) (W : α → ∀ i, (X i).DCut) :
    tensor (fun i => s.inf fun a => W a i) = s.inf (fun a => tensor (W a)) :=
  congrArg toDual (Cut.crossMany_finset_sup s (fun a i => ofDual (W a i)))

end DCut

namespace Hom

variable (f : ∀ i, X i ⟶ₒ Y i)

@[simp] theorem dker_tensor :
    (tensor f).dker = DCut.crossMany fun i => (f i).dker :=
  congrArg toDual (range_tensor f)

@[simp] theorem dcomap_crossMany (U : ∀ i, (X i).DCut) :
    (tensor f).dcomap (DCut.crossMany U) = DCut.crossMany fun i => (f i).dcomap (U i) :=
  congrArg toDual (map_tensor f (fun i => ofDual (U i)))

theorem drange_tensor_le :
    (tensor f).drange ≤ DCut.tensor (fun i => (f i).drange) :=
  crossMany_le_ker f

theorem dmap_tensor_le (V : ∀ i, (Y i).DCut) :
    (tensor f).dmap (DCut.tensor V) ≤ DCut.tensor (fun i => (f i).dmap (V i)) :=
  crossMany_le_comap f (fun i => ofDual (V i))

theorem tensor_le_dcomap (U : ∀ i, (X i).DCut) :
    DCut.tensor (fun i => (f i).dcomap (U i)) ≤ (tensor f).dcomap (DCut.tensor U) :=
  map_crossMany_le f (fun i => ofDual (U i))

variable {f}

theorem drange_tensor_epi (hf : ∀ i, Surjective (f i)) :
    (tensor f).drange = DCut.tensor (fun i => (f i).drange) :=
  congrArg toDual (ker_tensor_of_surjective hf)

theorem dmap_tensor_epi (hf : ∀ i, Surjective (f i)) (V : ∀ i, (Y i).DCut) :
    (tensor f).dmap (DCut.tensor V) = DCut.tensor fun i => (f i).dmap (V i) :=
  congrArg toDual (comap_crossMany_of_surjective hf (fun i => ofDual (V i)))

theorem dcomap_tensor_epi (hf : ∀ i, Surjective (f i)) (U : ∀ i, (X i).DCut) :
    (tensor f).dcomap (DCut.tensor U) = DCut.tensor fun i => (f i).dcomap (U i) :=
  congrArg toDual (map_crossMany_of_surjective hf (fun i => ofDual (U i)))

end Hom

namespace Iso

variable (e : ∀ i, X i ≅ₒ Y i)

theorem dmap_tensor (V : ∀ i, (Y i).DCut) :
    (tensor e).hom.dmap (DCut.tensor V) = DCut.tensor fun i => (e i).hom.dmap (V i) := by
  rw [tensor_hom]
  exact Hom.dmap_tensor_epi (fun i => (e i).bijective.2) V

theorem dcomap_tensor (U : ∀ i, (X i).DCut) :
    (tensor e).hom.dcomap (DCut.tensor U) = DCut.tensor fun i => (e i).hom.dcomap (U i) := by
  rw [tensor_hom]
  exact Hom.dcomap_tensor_epi (fun i => (e i).bijective.2) U

end Iso
end

/-! ### Wiring -/

variable {κ : Type*} [Finite κ] {β : ι → Type*} [∀ i, Finite (β i)] {n : ℕ}

@[simp] theorem dcomap_tensorEquiv_tensor (e : ι ≃ κ) {X : κ → C.Obj}
    (U : ∀ i, (X i).DCut) :
    (tensorEquiv e X).hom.dcomap (DCut.tensor (fun i : ι => U (e i))) =
      DCut.tensor U :=
  congrArg toDual (map_tensorEquiv_crossMany e (fun i => ofDual (U i)))

@[simp] theorem dcomap_tensorEmpty_tensor [IsEmpty ι] {X : ι → C.Obj}
    (U : ∀ i, (X i).DCut) :
    (tensorEmpty X).hom.dcomap (DCut.tensor U) =
      ⊤ :=
  congrArg toDual (map_tensorEmpty_crossMany (fun i => ofDual (U i)))

@[simp] theorem dcomap_tensorOne_tensor [Unique ι] {X : ι → C.Obj}
    (U : ∀ i, (X i).DCut) :
    (tensorOne X).hom.dcomap (DCut.tensor U) =
      U default :=
  congrArg toDual (map_tensorOne_crossMany (fun i => ofDual (U i)))

@[simp] theorem dcomap_tensorSum_tensor {X : ι ⊕ κ → C.Obj}
    (U : ∀ i, (X i).DCut) :
    (tensorSum X).hom.dcomap (DCut.tensor U) =
      DCut.tensor (fun i : ι => U (.inl i)) ⊗ᵈ DCut.tensor (fun j : κ => U (.inr j)) :=
  congrArg toDual (map_tensorSum_crossMany (fun i => ofDual (U i)))

@[simp] theorem dcomap_tensorProd_tensor {X : ι × κ → C.Obj}
    (U : ∀ i, (X i).DCut) :
    (tensorProd X).hom.dcomap (DCut.tensor U) =
      DCut.tensor (fun i : ι => DCut.tensor (fun j : κ => U (i,j))) :=
  congrArg toDual (map_tensorProd_crossMany (fun i => ofDual (U i)))

@[simp] theorem dcomap_tensorSigma_tensor {X : Sigma β → C.Obj}
    (U : ∀ i, (X i).DCut) :
    (tensorSigma X).hom.dcomap (DCut.tensor U) =
      DCut.tensor (fun i : ι => DCut.tensor (fun j : β i => U ⟨i,j⟩)) :=
  congrArg toDual (map_tensorSigma_crossMany (fun i => ofDual (U i)))

@[simp] theorem dcomap_tensorTens_tensor {X Y : ι → C.Obj}
    (U : ∀ i, (X i).DCut) (V : ∀ i, (Y i).DCut) :
    (tensorTens X Y).hom.dcomap (DCut.tensor (fun i => U i ⊗ᵈ V i)) =
      DCut.tensor U ⊗ᵈ DCut.tensor V :=
  congrArg toDual (map_tensorTens_crossMany (fun i => ofDual (U i))
    (fun i => ofDual (V i)))

@[simp] theorem dcomap_tensorOption_tensor {X : Option ι → C.Obj}
    (U : ∀ i, (X i).DCut) :
    (tensorOption X).hom.dcomap (DCut.tensor U) =
      U none ⊗ᵈ DCut.tensor (fun i : ι => U (some i)) :=
  congrArg toDual (map_tensorOption_crossMany (fun i => ofDual (U i)))

@[simp] theorem dcomap_tensorBool_tensor {X : Bool → C.Obj}
    (U : ∀ i, (X i).DCut) :
    (tensorBool X).hom.dcomap (DCut.tensor U) =
      U false ⊗ᵈ U true :=
  congrArg toDual (map_tensorBool_crossMany (fun i => ofDual (U i)))

@[simp] theorem dcomap_tensorFinTwo_tensor {X : Fin 2 → C.Obj}
    (U : ∀ i, (X i).DCut) :
    (tensorFinTwo X).hom.dcomap (DCut.tensor U) =
      U 0 ⊗ᵈ U 1 :=
  congrArg toDual (map_tensorFinTwo_crossMany (fun i => ofDual (U i)))

@[simp] theorem dcomap_tensorFinSucc_tensor {X : Fin (n+1) → C.Obj}
    (U : ∀ i, (X i).DCut) :
    (tensorFinSucc X).hom.dcomap (DCut.tensor U) =
      U 0 ⊗ᵈ DCut.tensor (fun i : Fin n => U i.succ) :=
  congrArg toDual (map_tensorFinSucc_crossMany (fun i => ofDual (U i)))

@[simp] theorem dcomap_tensorSplit_tensor (i₀ : ι) {X : ι → C.Obj}
    (U : ∀ i, (X i).DCut) :
    (tensorSplit i₀ X).hom.dcomap (DCut.tensor U) =
      U i₀ ⊗ᵈ DCut.tensor (fun i : {i // i ≠ i₀} => U i.val) :=
  congrArg toDual (map_tensorSplit_crossMany i₀ (fun i => ofDual (U i)))

@[simp] theorem dcomap_tensorSubtype_tensor (p : ι → Prop) {X : ι → C.Obj}
    (U : ∀ i, (X i).DCut) :
    (tensorSubtype p X).hom.dcomap (DCut.tensor U) =
      DCut.tensor (fun i : {i // p i} => U i.val) ⊗ᵈ DCut.tensor (fun i : {i // ¬p i} => U i.val) :=
  congrArg toDual (map_tensorSubtype_crossMany p (fun i => ofDual (U i)))

@[simp] theorem dcomap_tensorEquiv_symm_tensor (e : ι ≃ κ) {X : κ → C.Obj}
    (U : ∀ i, (X i).DCut) :
    (tensorEquiv e X).symm.hom.dcomap (DCut.tensor U) = DCut.tensor (fun i => U (e i)) :=
  congrArg toDual (map_tensorEquiv_symm_crossMany e (fun i => ofDual (U i)))

@[simp] theorem dcomap_tensorTens_symm_tensor {X Y : ι → C.Obj}
    (U : ∀ i, (X i).DCut) (V : ∀ i, (Y i).DCut) :
    (tensorTens X Y).symm.hom.dcomap (DCut.tensor U ⊗ᵈ DCut.tensor V) =
      DCut.tensor (fun i => U i ⊗ᵈ V i) :=
  congrArg toDual (map_tensorTens_symm_crossMany (fun i => ofDual (U i))
    (fun i => ofDual (V i)))

theorem dcomap_tensorSplit_tensor_update {X : ι → C.Obj} [DecidableEq ι]
    (U : ∀ i, (X i).DCut) (i : ι) (v : (X i).DCut) :
    (tensorSplit i X).hom.dcomap (DCut.tensor (update U i v)) =
      v ⊗ᵈ DCut.tensor (fun j : {j // j ≠ i} => U j.val) := by
  simp only [dcomap_tensorSplit_tensor, update_self]
  congr 2
  funext j
  exact update_of_ne j.property _ _

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
