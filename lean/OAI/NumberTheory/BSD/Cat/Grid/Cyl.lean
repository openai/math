module
public import OAI.NumberTheory.BSD.Cat.NCyl
public import OAI.NumberTheory.BSD.Cat.Grid.Complete
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Unary cylinders in finite tensor products

Coherence along the n-ary structural isos; boxes are meets of cylinders in flat stages, crosses
are joins of cylinders in general. Cylinders are complete lattice morphisms in full stages with
multiplicative volume.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Function

variable {C : Stage} [C.Tensor] {ι : Type*} [Finite ι]

section
variable {X : ι → C.Obj}

@[simp] theorem map_tensorSplit_cyl (i) (U : (X i).Cut) :
    (tensorSplit i X).hom.map (cyl X i U) = U ⊗ₛ ⊤ := by
  classical
  rw [cyl_def, map_tensorSplit_tensor_update, Cut.tensor_top]

theorem cyl_eq_crossMany [DecidableEq ι] (i) (U : (X i).Cut) :
    cyl X i U = Cut.crossMany (update (fun _ => ⊥) i U) := by
  apply (tensorSplit i X).hom_map_inj
  rw [map_tensorSplit_cyl, map_tensorSplit_crossMany_update, Cut.crossMany_bot, Cut.cross_bot]

namespace Cut

variable (U : ∀ i, (X i).Cut)

theorem crossMany_eq_sup_cyl [Fintype ι] :
    crossMany U = Finset.univ.sup fun i => cyl X i (U i) := by
  classical
  simp only [cyl_eq_crossMany, ← crossMany_finset_sup]
  apply congrArg
  funext i
  refine le_antisymm (Finset.le_sup_of_le (Finset.mem_univ i) ?_) (Finset.sup_le fun j _ => ?_)
  · simp
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]

theorem crossMany_eq_iSup_cyl [C.Full] : crossMany U = ⨆ i, cyl X i (U i) := by
  cases nonempty_fintype ι
  simp [crossMany_eq_sup_cyl, Finset.sup_eq_iSup]

variable [C.TensorFlat]

theorem tensor_eq_inf_cyl [Fintype ι] :
    tensor U = Finset.univ.inf fun i => cyl X i (U i) := by
  classical
  simp only [cyl_def, ← tensor_finset_inf]
  apply congrArg
  funext i
  refine le_antisymm (Finset.le_inf fun j _ => ?_) (Finset.inf_le_of_le (Finset.mem_univ i) ?_)
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  · simp

theorem tensor_eq_iInf_cyl [C.Full] : tensor U = ⨅ i, cyl X i (U i) := by
  cases nonempty_fintype ι
  simp [tensor_eq_inf_cyl, Finset.inf_eq_iInf]

end Cut
end

/-! ## Lattice morphisms -/

section
variable (X : ι → C.Obj) (i : ι)
open Classical

@[simp] theorem cyl_top : cyl X i ⊤ = ⊤ := by
  exact (cyl_eq_crossMany ..).trans (Cut.crossMany_update_top ..)

@[simp] theorem cyl_bot : cyl X i ⊥ = ⊥ :=
  (cyl_def ..).trans (Cut.tensor_update_bot ..)

theorem cyl_sup (U V : (X i).Cut) :
    cyl X i (U ⊔ V) = cyl X i U ⊔ cyl X i V :=
  Cut.tensor_update_sup (fun _ => ⊤) i U V

@[gcongr] theorem cyl_mono {U V : (X i).Cut} (h : U ≤ V) : cyl X i U ≤ cyl X i V := by
  rw [← sup_eq_right, ← cyl_sup, sup_eq_right.mpr h]

theorem cyl_finset_sup {α : Type*} (s : Finset α) (U : α → (X i).Cut) :
    cyl X i (s.sup U) = s.sup (fun a => cyl X i (U a)) :=
  Cut.tensor_update_finset_sup (fun _ => ⊤) i s U

theorem cyl_inf [C.TensorFlat] (U V : (X i).Cut) :
    cyl X i (U ⊓ V) = cyl X i U ⊓ cyl X i V := by
  rw [cyl_eq_crossMany, cyl_eq_crossMany i U, cyl_eq_crossMany i V, Cut.crossMany_update_inf]

theorem cyl_finset_inf [C.TensorFlat] {α : Type*} (s : Finset α) (U : α → (X i).Cut) :
    cyl X i (s.inf U) = s.inf (fun a => cyl X i (U a)) := by
  simp only [cyl_eq_crossMany, Cut.crossMany_update_finset_inf]

open HeckeWeil.AR
variable [C.TensorVol]
theorem len_cyl (U : (X i).Cut) :
    len (cyl X i U) = len U * (tensor fun j : {j // j ≠ i} => X j).vol := by
  rw [← Hom.len_map_of_injective (tensorSplit i X).injective, map_tensorSplit_cyl,
    Cut.len_tens, len_top]

theorem gap_cyl (U V : (X i).Cut) :
    gap (cyl X i U) (cyl X i V) = gap U V * (tensor fun j : {j // j ≠ i} => X j).vol := by
  rw [gap_eq_sup, ← cyl_sup, len_cyl, len_cyl, ← sub_mul, gap_eq_sup]

variable [C.Full]

theorem dist_cyl (U V : (X i).Cut) :
    dist (cyl X i U) (cyl X i V) = dist U V * (tensor fun j : {j // j ≠ i} => X j).vol := by
  rw [dist_eq_d1, d1, gap_cyl, gap_cyl, ← add_mul, dist_eq_d1]
  rfl

@[fun_prop] theorem continuous_cyl : Continuous (cyl X i) :=
  Cut.continuous_tensor (show Continuous (update (fun i => (⊤ : (X i).Cut)) _) from
    (continuous_update i).comp ((continuous_const (y := fun j => (⊤ : (X j).Cut))).prodMk continuous_id))

variable {α : Sort*} (U : α → (X i).Cut)

theorem cyl_iSup : cyl X i (⨆ a, U a) = ⨆ a, cyl X i (U a) :=
  Cut.tensor_update_iSup (fun _ => ⊤) i U

theorem cyl_iInf : cyl X i (⨅ a, U a) = ⨅ a, cyl X i (U a) := by
  simp only [cyl_eq_crossMany, Cut.crossMany_update_iInf]

def cylCL : CompleteLatticeHom (X i).Cut (tensor X).Cut where
  toFun := cyl X i
  map_sSup' s := by rw [sSup_image, sSup_eq_iSup]; simp only [cyl_iSup]
  map_sInf' s := by rw [sInf_image, sInf_eq_iInf]; simp only [cyl_iInf]

@[simp] theorem cylCL_coe : (cylCL X i : _ → _) = cyl X i := rfl
end

/-! ## Transport through arrows and structural isos -/

variable {κ : Type*} [Finite κ] {β : ι → Type*} [∀ i, Finite (β i)] {n : ℕ}
variable {X Y : ι → C.Obj}
open Classical

theorem Cut.tensor_eq_cyl {U : ∀ i, (X i).Cut} {i} {u : (X i).Cut}
    (hi : U i = u) (hr : ∀ j ≠ i, U j = ⊤) : tensor U = cyl X i u := by
  rw [cyl_def]
  refine congrArg tensor (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hij
  · rw [update_self]; exact hi
  · rw [update_of_ne hij]; exact hr _ hij

theorem Cut.tensor_le_cyl_of {U : ∀ i, (X i).Cut} {i} {u : (X i).Cut}
    (h : U i ≤ u) : tensor U ≤ cyl X i u := by
  rw [cyl_def]
  refine tensor_mono fun j => ?_
  rcases eq_or_ne j i with rfl | hij
  · rw [update_self]; exact h
  · rw [update_of_ne hij]; exact le_top

theorem Cut.cyl_le_crossMany_of {U : ∀ i, (X i).Cut} {i} {u : (X i).Cut}
    (h : u ≤ U i) : cyl X i u ≤ crossMany U := by
  rw [cyl_eq_crossMany]
  refine crossMany_mono fun j => ?_
  rcases eq_or_ne j i with rfl | hij
  · rw [update_self]; exact h
  · rw [update_of_ne hij]; exact bot_le

theorem Cut.tensor_le_cyl (U : ∀ i, (X i).Cut) (i) : tensor U ≤ cyl X i (U i) :=
  tensor_le_cyl_of le_rfl

theorem Cut.cyl_le_crossMany (U : ∀ i, (X i).Cut) (i) : cyl X i (U i) ≤ crossMany U :=
  cyl_le_crossMany_of le_rfl

theorem Cut.tensor_inf_cyl [C.TensorFlat] [DecidableEq ι]
    (U : ∀ i, (X i).Cut) (i) (u : (X i).Cut) :
    tensor U ⊓ cyl X i u = tensor (update U i (U i ⊓ u)) := by
  rw [cyl_def, ← tensor_inf]
  apply congrArg
  funext j
  rcases eq_or_ne j i with rfl | hij
  · simp
  · simp [hij]

theorem Cut.crossMany_sup_cyl [DecidableEq ι] (U : ∀ i, (X i).Cut) (i) (u : (X i).Cut) :
    crossMany U ⊔ cyl X i u = crossMany (update U i (U i ⊔ u)) := by
  rw [cyl_eq_crossMany, ← crossMany_sup]
  apply congrArg
  funext j
  rcases eq_or_ne j i with rfl | hij
  · simp
  · simp [hij]

namespace Hom

theorem map_cyl_le (f : ∀ i, X i ⟶ₒ Y i) (i) (U : (X i).Cut) :
    (tensor f).map (cyl X i U) ≤ cyl Y i ((f i).map U) := by
  rw [cyl_def, map_tensor]
  exact Cut.tensor_le_cyl_of (by simp)

theorem cyl_le_comap (f : ∀ i, X i ⟶ₒ Y i) (i) (V : (Y i).Cut) :
    cyl X i ((f i).comap V) ≤ (tensor f).comap (cyl Y i V) :=
  ((tensor f).gc _ _).mp ((map_cyl_le ..).trans (cyl_mono _ _ (((f i).gc _ _).mpr le_rfl)))

theorem map_cyl_of_rest_surjective {f : ∀ i, X i ⟶ₒ Y i} {i}
    (hf : ∀ j ≠ i, Surjective (f j)) (U : (X i).Cut) :
    (tensor f).map (cyl X i U) = cyl Y i ((f i).map U) := by
  rw [cyl_def, map_tensor]
  apply Cut.tensor_eq_cyl
  · simp
  · intro j h; simpa [h] using range_eq_top.mpr (hf j h)

theorem map_cyl_of_surjective {f : ∀ i, X i ⟶ₒ Y i}
    (hf : ∀ i, Surjective (f i)) (i) (U : (X i).Cut) :
    (tensor f).map (cyl X i U) = cyl Y i ((f i).map U) :=
  map_cyl_of_rest_surjective (fun j _ => hf j) U

variable [C.TensorFlat]

theorem map_cyl (f : ∀ i, X i ⟶ₒ Y i) (i) (U : (X i).Cut) :
    (tensor f).map (cyl X i U) = (tensor f).range ⊓ cyl Y i ((f i).map U) := by
  rw [cyl_def, map_tensor, range_tensor, Cut.tensor_inf_cyl, inf_eq_right.mpr (map_le_range ..)]
  apply congrArg
  funext j
  rcases eq_or_ne j i with rfl | hij
  · simp
  · simp [hij]

theorem comap_cyl (f : ∀ i, X i ⟶ₒ Y i) (i) (V : (Y i).Cut) :
    (tensor f).comap (cyl Y i V) = (tensor f).ker ⊔ cyl X i ((f i).comap V) := by
  have h : (f i).ker ≤ (f i).comap V := (f i).comap_mono bot_le
  rw [cyl_eq_crossMany, comap_crossMany, ker_tensor, Cut.crossMany_sup_cyl, sup_eq_right.mpr h]
  apply congrArg
  funext j
  rcases eq_or_ne j i with rfl | hij
  · simp
  · simp [hij]

theorem comap_cyl_of_injective {f : ∀ i, X i ⟶ₒ Y i}
    (hf : ∀ i, Injective (f i)) (i) (V : (Y i).Cut) :
    (tensor f).comap (cyl Y i V) = cyl X i ((f i).comap V) := by
  rw [comap_cyl, ker_eq_bot.mpr (tensor_injective hf), bot_sup_eq]
end Hom

-- `Iso.tensor_hom` is already a simp lemma.
theorem Iso.map_cyl (e : ∀ i, X i ≅ₒ Y i) (i) (U : (X i).Cut) :
    (tensor e).hom.map (cyl X i U) = cyl Y i ((e i).hom.map U) := by
  rw [Iso.tensor_hom]
  exact Hom.map_cyl_of_surjective (f := fun i => (e i).hom) (fun i => (e i).surjective) i U

private theorem tensor_eq_top {U : ∀ i, (X i).Cut} (h : ∀ i, U i = ⊤) :
    Cut.tensor U = ⊤ := by rw [show U = _ from funext h, Cut.tensor_top]

@[simp] theorem map_tensorEquiv_symm_cyl (e : ι ≃ κ) {X : κ → C.Obj}
    (i : ι) (U : (X (e i)).Cut) :
    (tensorEquiv e X).symm.hom.map (cyl X (e i) U) = cyl (fun i => X (e i)) i U := by
  rw [cyl_def, map_tensorEquiv_symm_tensor]
  exact Cut.tensor_eq_cyl (by simp) (fun j h => update_of_ne (e.injective.ne h) ..)

@[simp] theorem map_tensorEquiv_cyl (e : ι ≃ κ) {X : κ → C.Obj}
    (i : ι) (U : (X (e i)).Cut) :
    (tensorEquiv e X).hom.map (cyl (fun i => X (e i)) i U) = cyl X (e i) U := by
  rw [← map_tensorEquiv_symm_cyl]
  simp only [Iso.hom_symm_map]

@[simp] theorem map_tensorOne_cyl [Unique ι] (U : (X default).Cut) :
    (tensorOne X).hom.map (cyl X default U) = U := by
  rw [cyl_def, map_tensorOne_tensor, update_self]

@[simp] theorem map_tensorSum_cyl_inl {X : ι ⊕ κ → C.Obj}
    (i) (U : (X (.inl i)).Cut) :
    (tensorSum X).hom.map (cyl X (.inl i) U) = cyl (fun i => X (.inl i)) i U ⊗ₛ ⊤ := by
  rw [cyl_def, map_tensorSum_tensor]
  apply congrArg₂ Cut.tens
  · exact Cut.tensor_eq_cyl (by simp) (fun j h => update_of_ne (by simpa using h) ..)
  · exact tensor_eq_top (fun _ => update_of_ne (by simp) ..)

@[simp] theorem map_tensorSum_cyl_inr {X : ι ⊕ κ → C.Obj}
    (i) (U : (X (.inr i)).Cut) :
    (tensorSum X).hom.map (cyl X (.inr i) U) = ⊤ ⊗ₛ cyl (fun i => X (.inr i)) i U := by
  rw [cyl_def, map_tensorSum_tensor]
  apply congrArg₂ Cut.tens
  · exact tensor_eq_top (fun _ => update_of_ne (by simp) ..)
  · exact Cut.tensor_eq_cyl (by simp) (fun j h => update_of_ne (by simpa using h) ..)

@[simp] theorem map_tensorProd_cyl {X : ι × κ → C.Obj}
    (i j) (U : (X (i,j)).Cut) :
    (tensorProd X).hom.map (cyl X (i,j) U) =
      cyl (fun i => tensor fun j => X (i,j)) i (cyl (fun j => X (i,j)) j U) := by
  rw [cyl_def, map_tensorProd_tensor]
  apply Cut.tensor_eq_cyl
  · exact Cut.tensor_eq_cyl (by simp) (fun k h => update_of_ne (by simpa using h) ..)
  · intro k h
    exact tensor_eq_top (fun _ => update_of_ne (by simp [h]) ..)

@[simp] theorem map_tensorSigma_cyl {X : Sigma β → C.Obj}
    (i j) (U : (X ⟨i,j⟩).Cut) :
    (tensorSigma X).hom.map (cyl X ⟨i,j⟩ U) =
      cyl (fun i => tensor fun j => X ⟨i,j⟩) i (cyl (fun j => X ⟨i,j⟩) j U) := by
  rw [cyl_def, map_tensorSigma_tensor]
  apply Cut.tensor_eq_cyl
  · exact Cut.tensor_eq_cyl (by simp) (fun k h => update_of_ne (by simpa using h) ..)
  · intro k h
    exact tensor_eq_top (fun _ => update_of_ne (by simp [h]) ..)

@[simp] theorem map_tensorTens_symm_cyl (i) (U : (X i).Cut) (V : (Y i).Cut) :
    (tensorTens X Y).symm.hom.map (cyl X i U ⊗ₛ cyl Y i V) =
      cyl (fun i => X i ⊗ₒ Y i) i (U ⊗ₛ V) := by
  rw [cyl_def, cyl_def Y, map_tensorTens_symm_tensor]
  exact Cut.tensor_eq_cyl (by simp) (fun j h => by simp [h])

@[simp] theorem map_tensorTens_cyl (i) (U : (X i).Cut) (V : (Y i).Cut) :
    (tensorTens X Y).hom.map (cyl (fun i => X i ⊗ₒ Y i) i (U ⊗ₛ V)) =
      cyl X i U ⊗ₛ cyl Y i V := by
  rw [← map_tensorTens_symm_cyl, Iso.hom_symm_map]

theorem map_tensorTens_cyl_cross (i) (U : (X i).Cut) (V : (Y i).Cut) :
    (tensorTens X Y).hom.map (cyl (fun i => X i ⊗ₒ Y i) i (U.cross V)) =
      (cyl X i U).cross (cyl Y i V) := by
  rw [Cut.cross, Cut.cross, cyl_sup, Hom.map_sup, map_tensorTens_cyl, map_tensorTens_cyl,
    cyl_top, cyl_top]

@[simp] theorem map_tensorOption_cyl_none {X : Option ι → C.Obj} (U : (X none).Cut) :
    (tensorOption X).hom.map (cyl X none U) = U ⊗ₛ ⊤ := by
  rw [cyl_def, map_tensorOption_tensor, update_self]
  apply congrArg
  exact tensor_eq_top (fun _ => update_of_ne (by simp) ..)

@[simp] theorem map_tensorOption_cyl_some {X : Option ι → C.Obj} (i) (U : (X (some i)).Cut) :
    (tensorOption X).hom.map (cyl X (some i) U) =
      ⊤ ⊗ₛ cyl (fun i => X (some i)) i U := by
  rw [cyl_def, map_tensorOption_tensor, update_of_ne (show none ≠ some i by simp)]
  apply congrArg
  exact Cut.tensor_eq_cyl (by simp) (fun j h => update_of_ne (by simpa using h) ..)

@[simp] theorem map_tensorBool_cyl_false {X : Bool → C.Obj} (U : (X false).Cut) :
    (tensorBool X).hom.map (cyl X false U) = U ⊗ₛ ⊤ := by
  simp [cyl_def]

@[simp] theorem map_tensorBool_cyl_true {X : Bool → C.Obj} (U : (X true).Cut) :
    (tensorBool X).hom.map (cyl X true U) = ⊤ ⊗ₛ U := by
  simp [cyl_def]

@[simp] theorem map_tensorFinTwo_cyl_zero {X : Fin 2 → C.Obj} (U : (X 0).Cut) :
    (tensorFinTwo X).hom.map (cyl X 0 U) = U ⊗ₛ ⊤ := by
  simp [cyl_def]

@[simp] theorem map_tensorFinTwo_cyl_one {X : Fin 2 → C.Obj} (U : (X 1).Cut) :
    (tensorFinTwo X).hom.map (cyl X 1 U) = ⊤ ⊗ₛ U := by
  simp [cyl_def]

@[simp] theorem map_tensorFinSucc_cyl_zero {X : Fin (n+1) → C.Obj} (U : (X 0).Cut) :
    (tensorFinSucc X).hom.map (cyl X 0 U) = U ⊗ₛ ⊤ := by
  rw [cyl_def, map_tensorFinSucc_tensor, update_self]
  apply congrArg
  exact tensor_eq_top (fun i => update_of_ne i.succ_ne_zero ..)

@[simp] theorem map_tensorFinSucc_cyl_succ {X : Fin (n+1) → C.Obj}
    (i : Fin n) (U : (X i.succ).Cut) :
    (tensorFinSucc X).hom.map (cyl X i.succ U) =
      ⊤ ⊗ₛ cyl (fun j : Fin n => X j.succ) i U := by
  rw [cyl_def, map_tensorFinSucc_tensor, update_of_ne i.succ_ne_zero.symm]
  apply congrArg
  exact Cut.tensor_eq_cyl (by simp) (fun j h => update_of_ne (by simpa using h) ..)

theorem map_tensorSplit_cyl_ne {i j : ι} (h : j ≠ i) (U : (X j).Cut) :
    (tensorSplit i X).hom.map (cyl X j U) =
      ⊤ ⊗ₛ cyl (fun j : {j // j ≠ i} => X j) ⟨j, h⟩ U := by
  rw [cyl_def, map_tensorSplit_tensor, update_of_ne h.symm]
  apply congrArg
  exact Cut.tensor_eq_cyl (update_self ..) (fun k h => update_of_ne (fun e => h (Subtype.ext e)) ..)

theorem map_tensorSubtype_cyl_pos {p : ι → Prop} {i} (h : p i) (U : (X i).Cut) :
    (tensorSubtype p X).hom.map (cyl X i U) =
      cyl (fun i : {i // p i} => X i) ⟨i, h⟩ U ⊗ₛ ⊤ := by
  rw [cyl_def, map_tensorSubtype_tensor]
  apply congrArg₂ Cut.tens
  · exact Cut.tensor_eq_cyl (update_self ..) (fun k h => update_of_ne (fun e => h (Subtype.ext e)) ..)
  · exact tensor_eq_top (fun k => update_of_ne (fun e : k.val = i => k.property (e.symm ▸ h)) ..)

theorem map_tensorSubtype_cyl_neg {p : ι → Prop} {i} (h : ¬ p i) (U : (X i).Cut) :
    (tensorSubtype p X).hom.map (cyl X i U) =
      ⊤ ⊗ₛ cyl (fun i : {i // ¬ p i} => X i) ⟨i, h⟩ U := by
  rw [cyl_def, map_tensorSubtype_tensor]
  apply congrArg₂ Cut.tens
  · exact tensor_eq_top (fun k => update_of_ne (fun e : k.val = i => h (e ▸ k.property)) ..)
  · exact Cut.tensor_eq_cyl (update_self ..) (fun k h => update_of_ne (fun e => h (Subtype.ext e)) ..)
end OAI.NumberTheory.ShaFiniteness.Stage.Obj
