module

public import OAI.NumberTheory.BSD.C14.Dual.NTensor
import OAI.NumberTheory.BSD.Cat.Grid.Complete

/-!
# Dual n-ary boxes: flatness, lengths, completeness
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

open HeckeWeil.AR OrderDual Function
open scoped HeckeWeil.AR.DualLen

variable {C : Stage} [C.Tensor] {ι : Type*} {X Y : ι → C.Obj}

namespace DCut

variable [C.TensorVol] [Fintype ι] (U V : ∀ i, (X i).DCut)

@[simp] theorem len_tensor : len (tensor U) = ∏ i, len (U i) :=
  Cut.codim_crossMany (fun i => ofDual (U i))

theorem len_crossMany :
    len (crossMany U) = (∏ i, (X i).vol) - ∏ i, ((X i).vol - len (U i)) := by
  simp only [len_def, ofDual_crossMany, vol_tensor, Cut.len_tensor, sub_sub_cancel]

@[simp] theorem gap_tensor_crossMany :
    gap (tensor U) (crossMany V) = ∏ i, gap (U i) (V i) := by
  simp only [gap_def, ofDual_tensor, ofDual_crossMany, Cut.gap_tensor_crossMany]

end DCut

/-! ## Flatness -/

section flat
variable [C.TensorFlat]

section
variable [Finite ι]

namespace Hom

variable (f : ∀ i, X i ⟶ₒ Y i)

@[simp] theorem drange_tensor :
    (tensor f).drange = DCut.tensor fun i => (f i).drange :=
  congrArg toDual (ker_tensor f)

theorem dmap_tensor (V : ∀ i, (Y i).DCut) :
    (tensor f).dmap (DCut.tensor V) = DCut.tensor fun i => (f i).dmap (V i) :=
  congrArg toDual (comap_crossMany f (fun i => ofDual (V i)))

theorem dmap_crossMany (V : ∀ i, (Y i).DCut) :
    (tensor f).dmap (DCut.crossMany V) =
      DCut.tensor (fun i => (f i).drange) ⊓ DCut.crossMany (fun i => (f i).dmap (V i)) :=
  congrArg toDual (comap_tensor f (fun i => ofDual (V i)))

theorem dcomap_tensor (U : ∀ i, (X i).DCut) :
    (tensor f).dcomap (DCut.tensor U) =
      DCut.crossMany (fun i => (f i).dker) ⊔ DCut.tensor (fun i => (f i).dcomap (U i)) :=
  congrArg toDual (map_crossMany f (fun i => ofDual (U i)))

end Hom

namespace DCut

theorem crossMany_sup (U V : ∀ i, (X i).DCut) :
    crossMany (fun i => U i ⊔ V i) = crossMany U ⊔ crossMany V :=
  congrArg toDual (Cut.tensor_inf (fun i => ofDual (U i)) (fun i => ofDual (V i)))

variable [DecidableEq ι] (U : ∀ i, (X i).DCut) (i : ι)

theorem tensor_update_sup (u v : (X i).DCut) :
    tensor (update U i (u ⊔ v)) = tensor (update U i u) ⊔ tensor (update U i v) :=
  congrArg toDual (Cut.crossMany_update_inf (fun j => ofDual (U j)) i (ofDual u) (ofDual v))

end DCut

end

namespace DCut

variable {α : ι → Type*} (s : ∀ i, Finset (α i)) (V : ∀ i, α i → (X i).DCut)

theorem tensor_finset_sup_le [Finite ι] {W : (Obj.tensor X).DCut}
    (h : ∀ a : ∀ i, α i, (∀ i, a i ∈ s i) → tensor (fun i => V i (a i)) ≤ W) :
    tensor (fun i => (s i).sup (V i)) ≤ W :=
  Cut.le_crossMany_finset_inf s (fun i a => ofDual (V i a)) h

theorem tensor_finset_sup [Fintype ι] [DecidableEq ι] :
    tensor (fun i => (s i).sup (V i)) =
      (Fintype.piFinset s).sup (fun a => tensor (fun i => V i (a i))) :=
  congrArg toDual (Cut.crossMany_finset_inf s (fun i a => ofDual (V i a)))

end DCut
end flat

/-! ## Completeness -/

namespace DCut

variable [Finite ι] [C.TensorVol] [C.Full]
variable {T : Type*} [TopologicalSpace T] {f : T → ∀ i, (X i).DCut}

@[fun_prop] theorem continuous_tensor (h : Continuous f) :
    Continuous fun x => tensor (f x) :=
  Cut.continuous_crossMany (f := fun x i => ofDual (f x i)) h

@[fun_prop] theorem continuous_crossMany (h : Continuous f) :
    Continuous fun x => crossMany (f x) :=
  Cut.continuous_tensor (f := fun x i => ofDual (f x i)) h

variable {α : Sort*}

theorem tensor_iInf (U : α → ∀ i, (X i).DCut) :
    tensor (fun i => ⨅ a, U a i) = ⨅ a, tensor (U a) :=
  congrArg toDual (Cut.crossMany_iSup (fun a i => ofDual (U a i)))

theorem crossMany_iSup (U : α → ∀ i, (X i).DCut) :
    crossMany (fun i => ⨆ a, U a i) = ⨆ a, crossMany (U a) :=
  congrArg toDual (Cut.tensor_iInf (fun a i => ofDual (U a i)))

theorem tensor_update_iSup [DecidableEq ι] (U : ∀ i, (X i).DCut) (i : ι)
    (v : α → (X i).DCut) :
    tensor (update U i (⨆ a, v a)) = ⨆ a, tensor (update U i (v a)) :=
  congrArg toDual (Cut.crossMany_update_iInf (fun j => ofDual (U j)) i (fun a => ofDual (v a)))

variable {β : ι → Sort*} (U : ∀ i, β i → (X i).DCut)

theorem tensor_iSup :
    tensor (fun i => ⨆ a, U i a) = ⨆ a : ∀ i, β i, tensor (fun i => U i (a i)) :=
  congrArg toDual (Cut.crossMany_iInf (fun i a => ofDual (U i a)))

theorem crossMany_iInf :
    crossMany (fun i => ⨅ a, U i a) = ⨅ a : ∀ i, β i, crossMany (fun i => U i (a i)) :=
  congrArg toDual (Cut.tensor_iSup (fun i a => ofDual (U i a)))

end DCut
end OAI.NumberTheory.ShaFiniteness.Stage.Obj
