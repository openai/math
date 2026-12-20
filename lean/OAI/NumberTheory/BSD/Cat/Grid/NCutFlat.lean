module
public import OAI.NumberTheory.BSD.Cat.Grid.NCut
public import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
public import OAI.NumberTheory.BSD.Cat.NVol

/-!
# Flatness and size laws for n-ary tensor products

* Length formulas require `TensorVol` only.
* To identify the kernel of a tensor, it suffices that the inclusions
  of the images tensor injectively (e.g., if targets and image objects
  are individually flat).
* With `TensorFlat`, we have all the meet/image/preimage formulas.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

open Function

variable {C : Stage} [C.Tensor] {ι : Type*}

namespace Cut

open HeckeWeil.AR

variable [C.TensorVol]

private theorem len_tensor_aux [fin : Finite ι] [fi : Fintype ι] {X : ι → C.Obj}
    (U : ∀ i, (X i).Cut) :
    len (tensor U) = ∏ i, len (U i) := by
  induction ι, fin using finite_split_induction generalizing fi with
  | empty => simp [tensor_of_isEmpty]
  | split ι i ih =>
    classical
    rw [← Hom.len_map_of_injective (tensorSplit i X).injective,
      map_tensorSplit_tensor, len_tens, ih]
    exact (Fintype.prod_eq_mul_prod_subtype_ne (fun j => len (U j)) i).symm

variable [Fintype ι] {X : ι → C.Obj} (U V : ∀ i, (X i).Cut)

@[simp] theorem len_tensor : len (tensor U) = ∏ i, len (U i) :=
  len_tensor_aux U

theorem codim_crossMany :
    (Obj.tensor X).vol - len (crossMany U) = ∏ i, ((X i).vol - len (U i)) := by
  simpa only [vol_quot, vol_tensor] using Hom.vol_eq (crossManyQuotIso U).bijective

theorem len_crossMany :
    len (crossMany U) = (∏ i, (X i).vol) - ∏ i, ((X i).vol - len (U i)) := by
  rw [← codim_crossMany U, vol_tensor, sub_sub_cancel]

@[simp] theorem gap_tensor_crossMany :
    gap (tensor U) (crossMany V) = ∏ i, gap (U i) (V i) := by
  rw [← ker_tensor_proj, ← Hom.len_map, Hom.map_tensor, len_tensor]
  simp only [len_proj_map]

end Cut

variable [fin : Finite ι] {X Y : ι → C.Obj}

namespace Cut

variable (U : ∀ i, (X i).Cut)

theorem tensor_incl_injective_of_flat
    (hx : ∀ i, (X i).Flat) (hu : ∀ i, (U i).sub.Flat) :
    Injective (Hom.tensor fun i => (U i).incl) :=
  Hom.tensor_injective_of_flat (fun i => (U i).incl_injective) hu hx

def tensorSubIsoOf (h : Injective (Hom.tensor fun i => (U i).incl)) :
    Obj.tensor (fun i => (U i).sub) ≅ₒ (tensor U).sub :=
  (Hom.tensor fun i => (U i).incl).subIso h rfl

@[simp] theorem tensorSubIsoOf_hom (h) :
    (tensorSubIsoOf U h).hom = tensorSub U := rfl

@[simp] theorem tensorSubIsoOf_apply (h) (x) :
    tensorSubIsoOf U h x = tensorSub U x := rfl

end Cut

namespace Hom
variable (f : ∀ i, X i ⟶ₒ Y i)

theorem ker_tensor_of_injective
    (h : Injective (tensor fun i => (f i).range.incl)) :
    (tensor f).ker = Cut.crossMany fun i => (f i).ker := by
  calc
    _ = (tensor (fun i => (f i).range.incl) ∘ₒ tensor (fun i => (f i).toRange)).ker := by
      rw [tensor_comp_tensor]; rfl
    _ = _ := by
      rw [ker_comp, ker_eq_bot.mpr h, comap_bot,
        ker_tensor_of_surjective (fun i => (f i).toRange_surjective)]
      simp only [ker_toRange]

theorem ker_tensor_of_flat
    (hy : ∀ i, (Y i).Flat) (hu : ∀ i, (f i).range.sub.Flat) :
    (tensor f).ker = Cut.crossMany fun i => (f i).ker :=
  ker_tensor_of_injective f (Cut.tensor_incl_injective_of_flat _ hy hu)

end Hom

variable [C.TensorFlat]

namespace Hom
variable (f : ∀ i, X i ⟶ₒ Y i)

@[simp] theorem ker_tensor :
    (tensor f).ker = Cut.crossMany fun i => (f i).ker :=
  ker_tensor_of_flat f (fun _ => flat _) (fun _ => flat _)

theorem comap_crossMany (V : ∀ i, (Y i).Cut) :
    (tensor f).comap (Cut.crossMany V) = Cut.crossMany fun i => (f i).comap (V i) := by
  rw [← Cut.ker_tensor_proj, ← ker_comp, tensor_comp_tensor, ker_tensor]
  simp only [ker_comp, Cut.ker_proj]

theorem map_crossMany (U : ∀ i, (X i).Cut) :
    (tensor f).map (Cut.crossMany U) =
      Cut.tensor (fun i => (f i).range) ⊓ Cut.crossMany (fun i => (f i).map (U i)) := by
  rw [← range_tensor, ← map_comap, comap_crossMany]
  simp only [comap_map]
  rw [Cut.crossMany_sup (fun i => (f i).ker) U, ← ker_tensor, ← comap_map,
    map_comap, inf_eq_right.mpr (map_le_range ..)]

end Hom

omit [C.Tensor] [C.TensorFlat] in
private theorem NCutHomInf {P Q : C.Obj} (e : P ≅ₒ Q) (U V : P.Cut) :
    e.hom.map (U ⊓ V) = e.hom.map U ⊓ e.hom.map V := by
  rw [← Hom.map_inf_comap, Hom.comap_map_of_injective e.injective]

namespace Cut

variable (U V : ∀ i, (X i).Cut)

theorem tensor_inf :
    tensor (fun i => U i ⊓ V i) = tensor U ⊓ tensor V := by
  induction ι, fin using finite_split_induction with
  | empty => simp [tensor_of_isEmpty]
  | split ι i ih =>
    apply (tensorSplit i X).hom_map_inj
    simp only [NCutHomInf, map_tensorSplit_tensor]
    rw [ih (fun j => U j.val) (fun j => V j.val), tens_inf_inf]

theorem tensor_incl_injective :
    Injective (Hom.tensor fun i => (U i).incl) :=
  Hom.tensor_injective (fun i => (U i).incl_injective)

def tensorSubIso :
    Obj.tensor (fun i => (U i).sub) ≅ₒ (tensor U).sub :=
  tensorSubIsoOf U (tensor_incl_injective U)

@[simp] theorem tensorSubIso_hom : (tensorSubIso U).hom = tensorSub U := rfl
@[simp] theorem tensorSubIso_apply (x) : tensorSubIso U x = tensorSub U x := rfl

theorem tensorSub_injective : Injective (tensorSub U) :=
  (tensorSubIso U).injective

end Cut

namespace Hom

theorem comap_tensor (f : ∀ i, X i ⟶ₒ Y i) (V : ∀ i, (Y i).Cut) :
    (tensor f).comap (Cut.tensor V) =
      Cut.crossMany (fun i => (f i).ker) ⊔ Cut.tensor (fun i => (f i).comap (V i)) := by
  rw [← ker_tensor, ← comap_map, map_tensor]
  simp only [map_comap]
  rw [Cut.tensor_inf (fun i => (f i).range) V, ← range_tensor, ← map_comap, comap_map]
  exact (sup_eq_right.mpr (comap_mono _ bot_le)).symm

theorem comap_tensor_of_injective {f : ∀ i, X i ⟶ₒ Y i} (hf : ∀ i, Injective (f i))
    (V : ∀ i, (Y i).Cut) :
    (tensor f).comap (Cut.tensor V) = Cut.tensor (fun i => (f i).comap (V i)) := by
  simp [comap_tensor, fun i => ker_eq_bot.mpr (hf i)]

end Hom

namespace Cut

theorem tensor_finset_inf {α : Type*} (s : Finset α) (U : α → ∀ i, (X i).Cut) :
    tensor (fun i => s.inf fun a => U a i) = s.inf (fun a => tensor (U a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    simp only [Finset.inf_insert]
    rw [tensor_inf (U a) (fun i => s.inf fun a => U a i), ih]

section
variable [DecidableEq ι] (U : ∀ i, (X i).Cut) (i : ι)

theorem crossMany_update_inf (u v : (X i).Cut) :
    crossMany (update U i (u ⊓ v)) = crossMany (update U i u) ⊓ crossMany (update U i v) := by
  apply (tensorSplit i X).hom_map_inj
  simp only [map_tensorSplit_crossMany_update, inf_cross, NCutHomInf]

theorem crossMany_update_finset_inf {α : Type*} (s : Finset α) (v : α → (X i).Cut) :
    crossMany (update U i (s.inf v)) = s.inf (fun a => crossMany (update U i (v a))) := by
  classical
  induction s using Finset.induction_on <;> simp [crossMany_update_inf, crossMany_update_top, *]

end

variable {α : ι → Type*} (s : ∀ i, Finset (α i)) (V : ∀ i, α i → (X i).Cut)

theorem le_crossMany_finset_inf {W : (Obj.tensor X).Cut}
    (h : ∀ a : ∀ i, α i, (∀ i, a i ∈ s i) → W ≤ crossMany (fun i => V i (a i))) :
    W ≤ crossMany (fun i => (s i).inf (V i)) := by
  classical
  apply tensor_indep_subst (fun U => W ≤ crossMany U) _
    (fun i (b : ↥(s i)) => V i b.val)
  · exact fun b => h _ (fun i => (b i).property)
  · intro i u hu
    rw [crossMany_update_finset_inf]
    exact Finset.le_inf fun b hb => hu ⟨b,hb⟩

theorem crossMany_finset_inf [Fintype ι] [DecidableEq ι] :
    crossMany (fun i => (s i).inf (V i)) =
      (Fintype.piFinset s).inf (fun a => crossMany (fun i => V i (a i))) :=
  le_antisymm
    (Finset.le_inf fun _ ha => crossMany_mono fun i => Finset.inf_le (Fintype.mem_piFinset.mp ha i))
    (le_crossMany_finset_inf s V fun _ ha =>
      Finset.inf_le (f := fun a : ∀ i, α i => crossMany fun i => V i (a i)) (Fintype.mem_piFinset.mpr ha))

end Cut

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
