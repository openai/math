module

public import OAI.NumberTheory.BSD.C14.Dual.NCylinderDefs
public import OAI.NumberTheory.BSD.C14.Dual.NTensorFlat
public import OAI.NumberTheory.BSD.C14.Dual.Cylinder
import OAI.NumberTheory.BSD.Cat.Grid.NCut

/-!
# N-ary dual cylinders

* `dcyl X i U` cylinder in a tensor from a single factor.
* `dcyl_def`: via `DCut.tensor`.
* `DCut.tensor_eq_iInf`: n-ary box as intersection of cylinders.
* `dcomap_tensorSplit_dcyl`, `dcomap_tensorSplit_dcyl_ne`: peel one factor.
* `dcylCL`: bundle as complete lattice hom (in full, volume-respecting stages).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

open Function OrderDual HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

variable {C : Stage} [C.Tensor] {ι : Type*} {X Y : ι → C.Obj}

section
variable [Finite ι]

theorem dcomap_tensorSplit_dcyl (i : ι) (U : (X i).DCut) :
    (tensorSplit i X).hom.dcomap (dcyl X i U) = U ⊗ᵈ ⊤ := by
  classical
  apply ofDual.injective
  simp only [Hom.ofDual_dcomap, ofDual_dcyl, cyl_def, DCut.ofDual_tens, ofDual_top,
    map_tensorSplit_tensor_update, Cut.tensor_top, Cut.cross_bot]

theorem dcyl_def [DecidableEq ι] (X : ι → C.Obj) (i : ι) (U : (X i).DCut) :
    dcyl X i U = DCut.tensor (update (fun _ => ⊤) i U) := by
  apply (tensorSplit i X).dmapIso.symm.injective
  rw [Iso.dmapIso_symm_apply, Iso.dmapIso_symm_apply, dcomap_tensorSplit_dcyl,
    dcomap_tensorSplit_tensor_update, DCut.tensor_top]

theorem dcomap_tensorSplit_dcyl_ne (i : ι) (j : ι) (h : j ≠ i) (U : (X j).DCut) :
    (tensorSplit i X).hom.dcomap (dcyl X j U) =
      ⊤ ⊗ᵈ dcyl (fun k : {k // k ≠ i} => X k.val) ⟨j,h⟩ U := by
  classical
  rw [dcyl_def, dcyl_def, dcomap_tensorSplit_tensor, update_of_ne h.symm]
  congr 2
  funext k
  obtain rfl | hne := eq_or_ne k ⟨j,h⟩
  · simp
  · rw [update_of_ne (show k.val ≠ j from fun h => hne (Subtype.ext h)),
      update_of_ne hne]

theorem dcyl_crossMany [DecidableEq ι] (X : ι → C.Obj) (i : ι) (U : (X i).DCut) :
    dcyl X i U = DCut.crossMany (update (fun _ => ⊥) i U) :=
  congrArg toDual (cyl_def X i (ofDual U))

@[simp] theorem dcyl_top (X : ι → C.Obj) (i : ι) :
    dcyl X i ⊤ = ⊤ := by
  classical
  rw [dcyl_def]
  exact (congrArg DCut.tensor (update_eq_self i (fun j => (⊤ : (X j).DCut)))).trans
    (DCut.tensor_top _)

@[simp] theorem dcyl_bot (X : ι → C.Obj) (i : ι) :
    dcyl X i ⊥ = ⊥ := by
  classical
  rw [dcyl_def]
  exact DCut.tensor_of_bot i (update_self ..)

theorem dcyl_inf (X : ι → C.Obj) (i : ι) (U V : (X i).DCut) :
    dcyl X i (U ⊓ V) = dcyl X i U ⊓ dcyl X i V := by
  apply (tensorSplit i X).dmapIso.symm.injective
  simp only [Iso.dmapIso_symm_apply, Hom.dcomap_inf, dcomap_tensorSplit_dcyl, DCut.inf_tens]

@[gcongr] theorem dcyl_mono (X : ι → C.Obj) (i : ι) :
    Monotone (dcyl X i) :=
  fun _ _ h => by rw [← inf_eq_left, ← dcyl_inf, inf_eq_left.mpr h]

theorem dcyl_sup [C.TensorFlat] (X : ι → C.Obj) (i : ι) (U V : (X i).DCut) :
    dcyl X i (U ⊔ V) = dcyl X i U ⊔ dcyl X i V := by
  classical
  simp only [dcyl_def, DCut.tensor_update_sup]

namespace DCut

theorem tensor_le_dcyl (U : ∀ i, (X i).DCut) (i : ι) :
    tensor U ≤ dcyl X i (U i) := by
  classical
  rw [dcyl_def]
  apply tensor_mono
  intro j
  obtain rfl | h := eq_or_ne j i
  · rw [update_self]
  · rw [update_of_ne h]; exact le_top

theorem dcyl_le_crossMany (U : ∀ i, (X i).DCut) (i : ι) :
    dcyl X i (U i) ≤ crossMany U := by
  classical
  rw [dcyl_def]
  exact tensor_le_crossMany i (le_of_eq (update_self ..))

theorem le_tensor_iff_dcyl {W : (Obj.tensor X).DCut} (U : ∀ i, (X i).DCut) :
    W ≤ tensor U ↔ ∀ i, W ≤ dcyl X i (U i) := by
  refine ⟨fun h i => h.trans (tensor_le_dcyl U i), fun h => ?_⟩
  classical
  cases nonempty_fintype ι
  let F (i : ι) : ∀ j, (X j).DCut := update (fun _ => ⊤) i (U i)
  have r : U = fun j => Finset.univ.inf fun i => F i j := by
    funext j
    refine le_antisymm (Finset.le_inf fun i _ => ?_) ((Finset.inf_le (Finset.mem_univ j)).trans ?_)
    · obtain rfl | hji := eq_or_ne j i
      · simp [F]
      · simp [F, hji]
    · simp [F]
  rw [r, tensor_finset_inf]
  apply Finset.le_inf
  exact fun i _ => (h i).trans_eq (dcyl_def _ _ _)

theorem tensor_eq_iInf [C.Full] (U : ∀ i, (X i).DCut) :
    tensor U = ⨅ i, dcyl X i (U i) :=
  le_antisymm (le_iInf (tensor_le_dcyl _)) ((le_tensor_iff_dcyl _).mpr (iInf_le _))

end DCut

end


variable [Finite ι] [C.TensorVol]

theorem len_dcyl (X : ι → C.Obj) (i : ι) (U : (X i).DCut) :
    len (dcyl X i U) = len U * (tensor fun j : {j // j ≠ i} => X j.val).vol := by
  rw [← (tensorSplit i X).len_dcomap, dcomap_tensorSplit_dcyl, DCut.len_tens, DCut.len_top]

theorem gap_dcyl (X : ι → C.Obj) (i : ι) (U V : (X i).DCut) :
    gap (dcyl X i U) (dcyl X i V) =
      gap U V * (tensor fun j : {j // j ≠ i} => X j.val).vol := by
  rw [gap, ← dcyl_inf, len_dcyl, len_dcyl, gap, sub_mul]

variable [C.Full]

/-- Complete lattice hom of the dual cylinder. -/
def dcylCL (X : ι → C.Obj) (i : ι) :
    CompleteLatticeHom (X i).DCut (tensor X).DCut :=
  ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom (tensorSplit i X).dmapIso).comp
    ((X i).dcylL _)).copy
    (dcyl X i) (by
      funext U
      change dcyl X i U = (tensorSplit i X).hom.dmap (U ⊗ᵈ ⊤)
      rw [← dcomap_tensorSplit_dcyl, Iso.dmap_dcomap])

@[simp] theorem coe_dcylCL (X : ι → C.Obj) (i : ι) :
    ⇑(dcylCL X i) = dcyl X i := rfl

@[fun_prop] theorem continuous_dcyl (X : ι → C.Obj) (i : ι) :
    Continuous (dcyl X i) :=
  BSD.continuous_of_len_scale (dcyl_inf X i) (fun U => (len_dcyl X i U).trans (mul_comm ..))

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
