module
public import OAI.NumberTheory.BSD.Cat.Grid.NCutFlat
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.Cat.ScaleDefs

/-!
# Continuity, complete joins and meets of boxes and crosses
-/

public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut

variable {C : Stage} [C.Tensor] [C.TensorVol] [C.Full]
variable {α : Sort*} {T : Type*} [TopologicalSpace T]

attribute [local instance] tensorFlat_of_vol

section

variable {X Y : C.Obj} {f : T → X.Cut} {g : T → Y.Cut}

@[fun_prop] theorem continuous_tens (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => f x ⊗ₛ g x :=
  (X.rect Y).continuous_box_comp hf hg

@[fun_prop] theorem continuous_cross (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (f x).cross (g x) :=
  (X.rect Y).continuous_cross_comp hf hg

theorem iSup_tens (U : α → X.Cut) (V : Y.Cut) :
    (⨆ a, U a) ⊗ₛ V = ⨆ a, U a ⊗ₛ V :=
  (X.rect Y).box_iSup_left U V

theorem tens_iSup (U : X.Cut) (V : α → Y.Cut) :
    U ⊗ₛ (⨆ a, V a) = ⨆ a, U ⊗ₛ V a :=
  (X.rect Y).box_iSup_right U V

theorem tens_iInf_iInf (U : α → X.Cut) (V : α → Y.Cut) :
    (⨅ a, U a) ⊗ₛ (⨅ a, V a) = ⨅ a, U a ⊗ₛ V a :=
  (X.rect Y).box_iInf U V

theorem iInf_cross (U : α → X.Cut) (V : Y.Cut) :
    (⨅ a, U a).cross V = ⨅ a, (U a).cross V :=
  (X.rect Y).cross_iInf_left U V

theorem cross_iInf (U : X.Cut) (V : α → Y.Cut) :
    U.cross (⨅ a, V a) = ⨅ a, U.cross (V a) :=
  (X.rect Y).cross_iInf_right U V

theorem cross_iSup_iSup (U : α → X.Cut) (V : α → Y.Cut) :
    (⨆ a, U a).cross (⨆ a, V a) = ⨆ a, (U a).cross (V a) :=
  (X.rect Y).cross_iSup U V

end

variable {ι : Type*} [fin : Finite ι] {X : ι → C.Obj}

section

variable {f : T → ∀ i, (X i).Cut}

@[fun_prop] theorem continuous_tensor (hf : Continuous f) :
    Continuous fun x => tensor (f x) := by
  induction ι, fin using finite_split_induction with
  | empty => simp [tensor_of_isEmpty]; exact continuous_const
  | split ι i ih =>
    have h : Continuous fun x => (tensorSplit i X).hom.map (tensor (f x)) := by
      simp only [map_tensorSplit_tensor]
      apply continuous_tens ((continuous_apply i).comp hf)
      apply ih
      exact continuous_pi fun j => (continuous_apply j.val).comp hf
    simpa only [Iso.symm_hom_map] using (tensorSplit i X).symm.hom.continuous_map.comp' h

@[fun_prop] theorem continuous_crossMany (hf : Continuous f) :
    Continuous fun x => crossMany (f x) := by
  induction ι, fin using finite_split_induction with
  | empty => simp [crossMany_of_isEmpty]; exact continuous_const
  | split ι i ih =>
    have h : Continuous fun x => (tensorSplit i X).hom.map (crossMany (f x)) := by
      simp only [map_tensorSplit_crossMany]
      apply continuous_cross ((continuous_apply i).comp hf)
      apply ih
      exact continuous_pi fun j => (continuous_apply j.val).comp hf
    simpa only [Iso.symm_hom_map] using (tensorSplit i X).symm.hom.continuous_map.comp' h

end

theorem tensor_iInf (U : α → ∀ i, (X i).Cut) :
    tensor (fun i => ⨅ a, U a i) = ⨅ a, tensor (U a) := by
  simpa only [← iInf_apply] using BSD.map_iInf_of_continuous
    (continuous_tensor continuous_id') (tensor_top X) tensor_inf U

theorem crossMany_iSup (U : α → ∀ i, (X i).Cut) :
    crossMany (fun i => ⨆ a, U a i) = ⨆ a, crossMany (U a) := by
  simpa only [← iSup_apply] using BSD.map_iSup_of_continuous
    (continuous_crossMany continuous_id') (crossMany_bot X) crossMany_sup U

open Function

section
variable [DecidableEq ι] (U : ∀ i, (X i).Cut) (i : ι)

theorem tensor_update_iSup (v : α → (X i).Cut) :
    tensor (update U i (⨆ a, v a)) = ⨆ a, tensor (update U i (v a)) :=
  BSD.map_iSup_of_continuous
    (continuous_tensor (show Continuous (update U i) from
      (continuous_update i).comp ((continuous_const (y := U)).prodMk continuous_id)))
    (tensor_update_bot U i) (tensor_update_sup U i) v

theorem crossMany_update_iInf (v : α → (X i).Cut) :
    crossMany (update U i (⨅ a, v a)) = ⨅ a, crossMany (update U i (v a)) :=
  BSD.map_iInf_of_continuous
    (continuous_crossMany (show Continuous (update U i) from
      (continuous_update i).comp ((continuous_const (y := U)).prodMk continuous_id)))
    (crossMany_update_top U i) (crossMany_update_inf U i) v

end

variable {β : ι → Sort*} (U : ∀ i, β i → (X i).Cut)

theorem tensor_iSup :
    tensor (fun i => ⨆ a, U i a) = ⨆ a : ∀ i, β i, tensor (fun i => U i (a i)) := by
  classical
  apply le_antisymm _ (iSup_le fun _ => tensor_mono fun i => le_iSup (U i) _)
  refine tensor_indep_subst
    (fun V => tensor V ≤ ⨆ a : ∀ i, β i, tensor (fun i => U i (a i)))
    _ U (fun b => le_iSup_of_le b le_rfl) (fun i v h => ?_)
  rw [tensor_update_iSup]
  exact iSup_le h

theorem crossMany_iInf :
    crossMany (fun i => ⨅ a, U i a) = ⨅ a : ∀ i, β i, crossMany (fun i => U i (a i)) := by
  classical
  apply le_antisymm (le_iInf fun _ => crossMany_mono fun i => iInf_le (U i) _)
  refine tensor_indep_subst
    (fun V => (⨅ a : ∀ i, β i, crossMany (fun i => U i (a i))) ≤ crossMany V)
    _ U (fun b => iInf_le_of_le b le_rfl) (fun i v h => ?_)
  rw [crossMany_update_iInf]
  exact le_iInf h

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut
