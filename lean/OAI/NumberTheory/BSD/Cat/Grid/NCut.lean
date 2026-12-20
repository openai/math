module
public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
public import OAI.NumberTheory.BSD.Cat.NaryBasic
public import OAI.NumberTheory.BSD.Cat.NExact

/-!
# N-ary tensor boxes and crosses

All lemmas here are unconditional (right exact tensor).
Coherence manifests in `map_tensorSum_tensor` etc., which
transport boxes/crosses along the structural isos. These follow
by transporting ranges/kernels along the naturality squares.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj Function

variable {C : Stage}

namespace Sq

variable {A B X Y : C.Obj} {l : A ⟶ₒ X} {r : B ⟶ₒ Y}
variable {t : A ≅ₒ B} {b : X ≅ₒ Y}

theorem iso_map_range (h : Sq l r t.hom b.hom) : b.hom.map l.range = r.range := by
  rw [← Hom.range_comp, ← h.w, Hom.range_comp, Iso.range_hom, Hom.map_top]

theorem iso_map_ker (h : Sq l r t.hom b.hom) : t.hom.map l.ker = r.ker := by
  apply le_antisymm h.map_ker_le
  simpa using t.hom.map_mono h.hinv.map_ker_le

end Sq

namespace Obj

variable [C.Tensor] {ι : Type*} [Finite ι]
variable {κ : Type*} [Finite κ] {β : ι → Type*} [∀ i, Finite (β i)] {n : ℕ}

section

variable {X Y : ι → C.Obj}

namespace Hom

@[simp] theorem range_tensor (f : ∀ i, X i ⟶ₒ Y i) :
    (tensor f).range = Cut.tensor fun i => (f i).range := by
  calc
    _ = (tensor (fun i => (f i).range.incl) ∘ₒ tensor (fun i => (f i).toRange)).range := by
      rw [tensor_comp_tensor]; rfl
    _ = _ := by
      rw [range_comp, range_eq_top.mpr (tensor_surjective fun i => (f i).toRange_surjective)]
      rfl

@[simp] theorem map_tensor (f : ∀ i, X i ⟶ₒ Y i) (U : ∀ i, (X i).Cut) :
    (tensor f).map (Cut.tensor U) = Cut.tensor fun i => (f i).map (U i) := by
  rw [Cut.tensor, ← range_comp, tensor_comp_tensor, range_tensor]
  simp only [range_comp, Cut.range_incl]

theorem ker_tensor_of_surjective {f : ∀ i, X i ⟶ₒ Y i} (hf : ∀ i, Surjective (f i)) :
    (tensor f).ker = Cut.crossMany fun i => (f i).ker := by
  calc
    _ = ((Iso.tensor fun i => (f i).quotIso (hf i) rfl).hom ∘ₒ
          tensor (fun i => (f i).ker.proj)).ker := by
      rw [Iso.tensor_hom, tensor_comp_tensor]; rfl
    _ = _ := by rw [ker_comp, Iso.ker_hom]; rfl

end Hom

namespace Cut

@[simp] theorem tensor_top (X : ι → C.Obj) :
    tensor (fun i => (⊤ : (X i).Cut)) = ⊤ := by
  simpa only [Hom.range_id, tensor_id] using (Hom.range_tensor (fun i => (X i).id)).symm

@[simp] theorem crossMany_bot (X : ι → C.Obj) :
    crossMany (fun i => (⊥ : (X i).Cut)) = ⊥ := by
  simpa only [Hom.ker_id, tensor_id] using
    (Hom.ker_tensor_of_surjective (f := fun i => (X i).id) (fun _ => surjective_id)).symm

@[simp] theorem ker_tensor_proj (U : ∀ i, (X i).Cut) :
    (Hom.tensor fun i => (U i).proj).ker = crossMany U := rfl

end Cut

namespace Hom

variable {f : ∀ i, X i ⟶ₒ Y i}
variable {U : ∀ i, (X i).Cut} {V : ∀ i, (Y i).Cut}

theorem map_tensor_le_tensor (h : ∀ i, (f i).map (U i) ≤ V i) :
    (tensor f).map (Cut.tensor U) ≤ Cut.tensor V :=
  (Sq.tensor fun i =>
    show Sq (U i).incl (V i).incl ((f i).subMap _ _ (h i)) (f i) from ⟨rfl⟩).map_range_le

theorem map_crossMany_le_crossMany (h : ∀ i, (f i).map (U i) ≤ V i) :
    (tensor f).map (Cut.crossMany U) ≤ Cut.crossMany V :=
  (Sq.tensor fun i =>
    show Sq (U i).proj (V i).proj (f i) ((f i).quotMap _ _ (h i)) from ⟨rfl⟩).map_ker_le

variable (f)

theorem map_crossMany_le (U : ∀ i, (X i).Cut) :
    (tensor f).map (Cut.crossMany U) ≤ Cut.crossMany (fun i => (f i).map (U i)) :=
  map_crossMany_le_crossMany fun _ => le_rfl

theorem crossMany_le_comap (V : ∀ i, (Y i).Cut) :
    Cut.crossMany (fun i => (f i).comap (V i)) ≤ (tensor f).comap (Cut.crossMany V) :=
  map_le.mp (map_crossMany_le_crossMany fun i => ((f i).gc _ _).mpr le_rfl)

theorem crossMany_le_ker : Cut.crossMany (fun i => (f i).ker) ≤ (tensor f).ker := by
  simpa using crossMany_le_comap f (fun _ => ⊥)

variable {f}

theorem comap_crossMany_of_surjective (hf : ∀ i, Surjective (f i)) (V : ∀ i, (Y i).Cut) :
    (tensor f).comap (Cut.crossMany V) = Cut.crossMany (fun i => (f i).comap (V i)) := by
  have h (i : ι) : Surjective ((V i).proj ∘ₒ f i) := (V i).proj_surjective.comp (hf i)
  rw [← Cut.ker_tensor_proj, ← ker_comp, tensor_comp_tensor, ker_tensor_of_surjective h]
  simp only [ker_comp, Cut.ker_proj]

end Hom

namespace Cut

variable {U V : ∀ i, (X i).Cut}

@[gcongr] theorem tensor_mono (h : ∀ i, U i ≤ V i) : tensor U ≤ tensor V := by
  rw [← Hom.id_map (tensor U), ← tensor_id]
  exact Hom.map_tensor_le_tensor (fun i => (Hom.id_map _).trans_le (h i))

@[gcongr] theorem crossMany_mono (h : ∀ i, U i ≤ V i) : crossMany U ≤ crossMany V := by
  rw [← Hom.id_map (crossMany U), ← tensor_id]
  exact Hom.map_crossMany_le_crossMany (fun i => (Hom.id_map _).trans_le (h i))

theorem tensor_of_isEmpty [IsEmpty ι] (U : ∀ i, (X i).Cut) : tensor U = ⊤ := by
  rw [show U = fun _ => ⊤ by exact funext (fun i => isEmptyElim i), tensor_top]

theorem crossMany_of_isEmpty [IsEmpty ι] (U : ∀ i, (X i).Cut) : crossMany U = ⊥ := by
  rw [show U = fun _ => ⊥ by exact funext (fun i => isEmptyElim i), crossMany_bot]

end Cut

end

/-! ## Wiring -/

section

local infixr:72 " ⋈ " => Cut.cross

attribute [local simp] Hom.tensor_surjective Hom.tens_surjective Cut.proj_surjective
  Hom.ker_tensor_of_surjective Hom.ker_tens_of_surjective

@[simp] theorem map_tensorEquiv_tensor (e : ι ≃ κ) {X : κ → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorEquiv e X).hom.map (Cut.tensor (fun i : ι => U (e i))) =
      Cut.tensor U := by
  simpa using
    (tensorEquiv_sq e (fun i => (U i).incl)).flip.iso_map_range

@[simp] theorem map_tensorEquiv_crossMany (e : ι ≃ κ) {X : κ → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorEquiv e X).hom.map (Cut.crossMany (fun i : ι => U (e i))) =
      Cut.crossMany U := by
  simpa using
    (tensorEquiv_sq e (fun i => (U i).proj)).flip.iso_map_ker

@[simp] theorem map_tensorEmpty_tensor [IsEmpty ι] {X : ι → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorEmpty X).hom.map (Cut.tensor U) =
      ⊤ := by
  simpa using
    (tensorEmpty_sq (fun i => (U i).incl)).flip.iso_map_range

@[simp] theorem map_tensorEmpty_crossMany [IsEmpty ι] {X : ι → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorEmpty X).hom.map (Cut.crossMany U) =
      ⊥ := by
  simpa using
    (tensorEmpty_sq (fun i => (U i).proj)).flip.iso_map_ker

@[simp] theorem map_tensorOne_tensor [Unique ι] {X : ι → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorOne X).hom.map (Cut.tensor U) =
      U default := by
  simpa using
    (tensorOne_sq (fun i => (U i).incl)).flip.iso_map_range

@[simp] theorem map_tensorOne_crossMany [Unique ι] {X : ι → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorOne X).hom.map (Cut.crossMany U) =
      U default := by
  simpa using
    (tensorOne_sq (fun i => (U i).proj)).flip.iso_map_ker

@[simp] theorem map_tensorSum_tensor {X : ι ⊕ κ → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorSum X).hom.map (Cut.tensor U) =
      Cut.tensor (fun i : ι => U (.inl i)) ⊗ₛ Cut.tensor (fun j : κ => U (.inr j)) := by
  simpa using
    (tensorSum_sq (fun i => (U i).incl)).flip.iso_map_range

@[simp] theorem map_tensorSum_crossMany {X : ι ⊕ κ → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorSum X).hom.map (Cut.crossMany U) =
      Cut.crossMany (fun i : ι => U (.inl i)) ⋈ Cut.crossMany (fun j : κ => U (.inr j)) := by
  simpa using
    (tensorSum_sq (fun i => (U i).proj)).flip.iso_map_ker

@[simp] theorem map_tensorProd_tensor {X : ι × κ → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorProd X).hom.map (Cut.tensor U) =
      Cut.tensor (fun i : ι => Cut.tensor (fun j : κ => U (i,j))) := by
  simpa using
    (tensorProd_sq (fun i => (U i).incl)).flip.iso_map_range

@[simp] theorem map_tensorProd_crossMany {X : ι × κ → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorProd X).hom.map (Cut.crossMany U) =
      Cut.crossMany (fun i : ι => Cut.crossMany (fun j : κ => U (i,j))) := by
  simpa using
    (tensorProd_sq (fun i => (U i).proj)).flip.iso_map_ker

@[simp] theorem map_tensorSigma_tensor {X : Sigma β → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorSigma X).hom.map (Cut.tensor U) =
      Cut.tensor (fun i : ι => Cut.tensor (fun j : β i => U ⟨i,j⟩)) := by
  simpa using
    (tensorSigma_sq (fun i => (U i).incl)).flip.iso_map_range

@[simp] theorem map_tensorSigma_crossMany {X : Sigma β → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorSigma X).hom.map (Cut.crossMany U) =
      Cut.crossMany (fun i : ι => Cut.crossMany (fun j : β i => U ⟨i,j⟩)) := by
  simpa using
    (tensorSigma_sq (fun i => (U i).proj)).flip.iso_map_ker

@[simp] theorem map_tensorTens_tensor {X Y : ι → C.Obj}
    (U : ∀ i, (X i).Cut) (V : ∀ i, (Y i).Cut) :
    (tensorTens X Y).hom.map (Cut.tensor (fun i => U i ⊗ₛ V i)) =
      Cut.tensor U ⊗ₛ Cut.tensor V := by
  simpa using
    (tensorTens_sq (fun i => (U i).incl) (fun i => (V i).incl)).flip.iso_map_range

@[simp] theorem map_tensorTens_crossMany {X Y : ι → C.Obj}
    (U : ∀ i, (X i).Cut) (V : ∀ i, (Y i).Cut) :
    (tensorTens X Y).hom.map (Cut.crossMany (fun i => U i ⋈ V i)) =
      Cut.crossMany U ⋈ Cut.crossMany V := by
  simpa using
    (tensorTens_sq (fun i => (U i).proj) (fun i => (V i).proj)).flip.iso_map_ker

@[simp] theorem map_tensorOption_tensor {X : Option ι → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorOption X).hom.map (Cut.tensor U) =
      U none ⊗ₛ Cut.tensor (fun i : ι => U (some i)) := by
  simpa using
    (tensorOption_sq (fun i => (U i).incl)).flip.iso_map_range

@[simp] theorem map_tensorOption_crossMany {X : Option ι → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorOption X).hom.map (Cut.crossMany U) =
      U none ⋈ Cut.crossMany (fun i : ι => U (some i)) := by
  simpa using
    (tensorOption_sq (fun i => (U i).proj)).flip.iso_map_ker

@[simp] theorem map_tensorBool_tensor {X : Bool → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorBool X).hom.map (Cut.tensor U) =
      U false ⊗ₛ U true := by
  simpa using
    (tensorBool_sq (fun i => (U i).incl)).flip.iso_map_range

@[simp] theorem map_tensorBool_crossMany {X : Bool → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorBool X).hom.map (Cut.crossMany U) =
      U false ⋈ U true := by
  simpa using
    (tensorBool_sq (fun i => (U i).proj)).flip.iso_map_ker

@[simp] theorem map_tensorFinTwo_tensor {X : Fin 2 → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorFinTwo X).hom.map (Cut.tensor U) =
      U 0 ⊗ₛ U 1 := by
  simpa using
    (tensorFinTwo_sq (fun i => (U i).incl)).flip.iso_map_range

@[simp] theorem map_tensorFinTwo_crossMany {X : Fin 2 → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorFinTwo X).hom.map (Cut.crossMany U) =
      U 0 ⋈ U 1 := by
  simpa using
    (tensorFinTwo_sq (fun i => (U i).proj)).flip.iso_map_ker

@[simp] theorem map_tensorFinSucc_tensor {X : Fin (n+1) → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorFinSucc X).hom.map (Cut.tensor U) =
      U 0 ⊗ₛ Cut.tensor (fun i : Fin n => U i.succ) := by
  simpa using
    (tensorFinSucc_sq (fun i => (U i).incl)).flip.iso_map_range

@[simp] theorem map_tensorFinSucc_crossMany {X : Fin (n+1) → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorFinSucc X).hom.map (Cut.crossMany U) =
      U 0 ⋈ Cut.crossMany (fun i : Fin n => U i.succ) := by
  simpa using
    (tensorFinSucc_sq (fun i => (U i).proj)).flip.iso_map_ker

@[simp] theorem map_tensorSplit_tensor (i₀ : ι) {X : ι → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorSplit i₀ X).hom.map (Cut.tensor U) =
      U i₀ ⊗ₛ Cut.tensor (fun i : {i // i ≠ i₀} => U i.val) := by
  simpa using
    (tensorSplit_sq i₀ (fun i => (U i).incl)).flip.iso_map_range

@[simp] theorem map_tensorSplit_crossMany (i₀ : ι) {X : ι → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorSplit i₀ X).hom.map (Cut.crossMany U) =
      U i₀ ⋈ Cut.crossMany (fun i : {i // i ≠ i₀} => U i.val) := by
  simpa using
    (tensorSplit_sq i₀ (fun i => (U i).proj)).flip.iso_map_ker

@[simp] theorem map_tensorSubtype_tensor (p : ι → Prop) {X : ι → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorSubtype p X).hom.map (Cut.tensor U) =
      Cut.tensor (fun i : {i // p i} => U i.val) ⊗ₛ Cut.tensor (fun i : {i // ¬p i} => U i.val) := by
  simpa using
    (tensorSubtype_sq p (fun i => (U i).incl)).flip.iso_map_range

@[simp] theorem map_tensorSubtype_crossMany (p : ι → Prop) {X : ι → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorSubtype p X).hom.map (Cut.crossMany U) =
      Cut.crossMany (fun i : {i // p i} => U i.val) ⋈ Cut.crossMany (fun i : {i // ¬p i} => U i.val) := by
  simpa using
    (tensorSubtype_sq p (fun i => (U i).proj)).flip.iso_map_ker

end

@[simp] theorem map_tensorEquiv_symm_tensor (e : ι ≃ κ) {X : κ → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorEquiv e X).symm.hom.map (Cut.tensor U) = Cut.tensor (fun i => U (e i)) := by
  rw [← map_tensorEquiv_tensor e U, Iso.symm_hom_map]

@[simp] theorem map_tensorEquiv_symm_crossMany (e : ι ≃ κ) {X : κ → C.Obj}
    (U : ∀ i, (X i).Cut) :
    (tensorEquiv e X).symm.hom.map (Cut.crossMany U) = Cut.crossMany (fun i => U (e i)) := by
  rw [← map_tensorEquiv_crossMany e U, Iso.symm_hom_map]

variable {X Y : ι → C.Obj}

@[simp] theorem map_tensorTens_symm_tensor (U : ∀ i, (X i).Cut) (V : ∀ i, (Y i).Cut) :
    (tensorTens X Y).symm.hom.map (Cut.tensor U ⊗ₛ Cut.tensor V) =
      Cut.tensor (fun i => U i ⊗ₛ V i) := by
  rw [← map_tensorTens_tensor, Iso.symm_hom_map]

@[simp] theorem map_tensorTens_symm_crossMany (U : ∀ i, (X i).Cut) (V : ∀ i, (Y i).Cut) :
    (tensorTens X Y).symm.hom.map ((Cut.crossMany U).cross (Cut.crossMany V)) =
      Cut.crossMany (fun i => (U i).cross (V i)) := by
  rw [← map_tensorTens_crossMany, Iso.symm_hom_map]

section
omit [C.Tensor]

private theorem NCutMapLeMap {P Q : C.Obj} (e : P ≅ₒ Q) {U V : P.Cut} :
    e.hom.map U ≤ e.hom.map V ↔ U ≤ V :=
  ⟨fun h => by simpa using e.symm.hom.map_mono h, fun h => e.hom.map_mono h⟩

theorem Iso.hom_map_inj {P Q : C.Obj} (e : P ≅ₒ Q) : Injective e.hom.map :=
  LeftInverse.injective (e.symm_hom_map)

end

namespace Cut

variable (i : ι) {U V : ∀ i, (X i).Cut}

theorem tensor_of_bot (h : U i = ⊥) : tensor U = ⊥ := by
  apply (tensorSplit i X).hom_map_inj
  simp [h]

theorem crossMany_of_top (h : U i = ⊤) : crossMany U = ⊤ := by
  apply (tensorSplit i X).hom_map_inj
  simp [h]

theorem tensor_le_crossMany (h : U i ≤ V i) :
    tensor U ≤ crossMany V := by
  rw [← NCutMapLeMap (tensorSplit i X), map_tensorSplit_tensor,
    map_tensorSplit_crossMany]
  exact (tens_mono h le_rfl).trans (tens_le_cross_left ..)

end Cut

end Obj

/-- Induct by peeling off one element of a finite type. -/
@[elab_as_elim]
theorem finite_split_induction {motive : (ι : Type*) → [Finite ι] → Prop}
    (empty : ∀ (ι) [Finite ι] [IsEmpty ι], motive ι)
    (split : ∀ (ι) [Finite ι] (i : ι), motive {j : ι // j ≠ i} → motive ι)
    (ι) (h : Finite ι) : @motive ι h := by
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | _ _ ih =>
    cases isEmpty_or_nonempty ι with
    | inl h => exact empty _
    | inr h =>
      obtain ⟨i⟩ := h
      refine split ι i (ih (Nat.card {j : ι // j ≠ i}) ?_ _ inferInstance rfl)
      rw [← hn]
      classical
      cases nonempty_fintype ι
      simp only [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)

namespace Obj

variable [C.Tensor] {ι : Type*} [fin : Finite ι] {X Y : ι → C.Obj}

namespace Cut

theorem crossMany_sup (U V : ∀ i, (X i).Cut) :
    crossMany (fun i => U i ⊔ V i) = crossMany U ⊔ crossMany V := by
  induction ι, fin using finite_split_induction with
  | empty => simp [crossMany_of_isEmpty]
  | split ι i ih =>
    apply (tensorSplit i X).hom_map_inj
    simp only [Hom.map_sup, map_tensorSplit_crossMany]
    rw [ih (fun j => U j.val) (fun j => V j.val), cross_sup_sup]

theorem crossMany_finset_sup {α : Type*} (s : Finset α) (U : α → ∀ i, (X i).Cut) :
    crossMany (fun i => s.sup fun a => U a i) = s.sup (fun a => crossMany (U a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    simp only [Finset.sup_insert]
    rw [crossMany_sup (U a) (fun i => s.sup fun a => U a i), ih]

end Cut

theorem Hom.map_crossMany_of_surjective {f : ∀ i, X i ⟶ₒ Y i}
    (hf : ∀ i, Surjective (f i)) (U : ∀ i, (X i).Cut) :
    (tensor f).map (Cut.crossMany U) = Cut.crossMany (fun i => (f i).map (U i)) := by
  conv => rhs; rw [← map_comap_of_surjective (tensor_surjective hf) (Cut.crossMany _),
    comap_crossMany_of_surjective hf]
  simp only [comap_map]
  rw [Cut.crossMany_sup (fun i => (f i).ker) U,
    ←ker_tensor_of_surjective hf, ←comap_map,
    map_comap_of_surjective (tensor_surjective hf)]

/-- Simultaneously substitute each entry deduced separately from a family. -/
theorem tensor_indep_subst [DecidableEq ι]
    {A : ι → Type*} {B : ι → Sort*}
    (P : (∀ i, A i) → Prop) (v : ∀ i, A i) (w : ∀ i, B i → A i)
    (base : ∀ b : ∀ i, B i, P fun i => w i (b i))
    (step : ∀ i u, (∀ b, P (update u i (w i b))) → P (update u i (v i))) : P v := by
  have aux (s : Finset ι) (u : ∀ i, A i)
      (h : ∀ i, i ∈ s ∧ u i = v i ∨ ∃ b, w i b = u i) : P u := by
    induction s using Finset.induction_on generalizing u with
    | empty =>
      choose b hb using (fun i => (h i).resolve_left (by simp))
      exact (funext hb) ▸ base b
    | insert i s _ ih =>
      have k (j) (hne : j ≠ i) : j ∈ s ∧ u j = v j ∨ ∃ b, w j b = u j := by
        simpa only [Finset.mem_insert, hne, false_or] using h j
      rcases h i with ⟨_, e⟩ | hi
      · rw [show u = update u i (v i) by rw [← e, update_eq_self]]
        apply step
        intro b
        apply ih
        intro j
        rcases eq_or_ne j i with rfl|hji
        · exact Or.inr ⟨b, (update_self ..).symm⟩
        · rw [update_of_ne hji]; exact k j hji
      · apply ih
        intro j
        rcases eq_or_ne j i with rfl|hji
        · exact Or.inr hi
        · exact k j hji
  cases nonempty_fintype ι
  exact aux Finset.univ v (fun _ => Or.inl ⟨Finset.mem_univ _, rfl⟩)

section

variable [DecidableEq ι] (U : ∀ i, (X i).Cut) (i : ι)

theorem map_tensorSplit_tensor_update (v : (X i).Cut) :
    (tensorSplit i X).hom.map (Cut.tensor (update U i v)) =
      v ⊗ₛ Cut.tensor (fun j : {j // j ≠ i} => U j.val) := by
  simp only [map_tensorSplit_tensor, update_self]
  congr 2
  funext j
  exact update_of_ne j.property _ _

theorem map_tensorSplit_crossMany_update (v : (X i).Cut) :
    (tensorSplit i X).hom.map (Cut.crossMany (update U i v)) =
      v.cross (Cut.crossMany (fun j : {j // j ≠ i} => U j.val)) := by
  simp only [map_tensorSplit_crossMany, update_self]
  congr 2
  funext j
  exact update_of_ne j.property _ _

namespace Cut

theorem tensor_update_bot : tensor (update U i ⊥) = ⊥ :=
  tensor_of_bot i (update_self ..)

theorem crossMany_update_top : crossMany (update U i ⊤) = ⊤ :=
  crossMany_of_top i (update_self ..)

theorem tensor_update_sup (u v : (X i).Cut) :
    tensor (update U i (u ⊔ v)) = tensor (update U i u) ⊔ tensor (update U i v) := by
  apply (tensorSplit i X).hom_map_inj
  simp only [map_tensorSplit_tensor_update, sup_tens, Hom.map_sup]

theorem tensor_update_finset_sup {α : Type*} (s : Finset α) (v : α → (X i).Cut) :
    tensor (update U i (s.sup v)) = s.sup (fun a => tensor (update U i (v a))) := by
  classical
  induction s using Finset.induction_on <;> simp [tensor_update_sup, tensor_update_bot, *]

end Cut
end

namespace Cut

variable {α : ι → Type*} (s : ∀ i, Finset (α i)) (V : ∀ i, α i → (X i).Cut)

/-- To prove a box of joins lies in W it suffices to check all subboxes. -/
theorem tensor_finset_sup_le {W : (Obj.tensor X).Cut}
    (h : ∀ a : ∀ i, α i, (∀ i, a i ∈ s i) → tensor (fun i => V i (a i)) ≤ W) :
    tensor (fun i => (s i).sup (V i)) ≤ W := by
  classical
  apply tensor_indep_subst (fun U => tensor U ≤ W) _
    (fun i (b : ↥(s i)) => V i b.val)
  · exact fun b => h _ (fun i => (b i).property)
  · intro i u hu
    rw [tensor_update_finset_sup]
    exact Finset.sup_le fun b hb => hu ⟨b,hb⟩

theorem tensor_finset_sup [Fintype ι] [DecidableEq ι] :
    tensor (fun i => (s i).sup (V i)) =
      (Fintype.piFinset s).sup (fun a => tensor (fun i => V i (a i))) :=
  le_antisymm
    (tensor_finset_sup_le s V fun _ ha =>
      Finset.le_sup (f := fun a : ∀ i, α i => tensor fun i => V i (a i)) (Fintype.mem_piFinset.mpr ha))
    (Finset.sup_le fun _ ha => tensor_mono fun i => Finset.le_sup (Fintype.mem_piFinset.mp ha i))

/-! ## Subobject and quotient -/

variable (U : ∀ i, (X i).Cut)

/-- Surjection to the box subobject. -/
def tensorSub : Obj.tensor (fun i => (U i).sub) ⟶ₒ (tensor U).sub :=
  (Hom.tensor fun i => (U i).incl).toRange

@[simp] theorem incl_tensorSub (x) :
    (tensor U).incl (tensorSub U x) = Hom.tensor (fun i => (U i).incl) x := rfl

@[simp] theorem incl_comp_tensorSub :
    (tensor U).incl ∘ₒ tensorSub U = Hom.tensor (fun i => (U i).incl) := rfl

theorem tensorSub_surjective : Surjective (tensorSub U) :=
  Hom.toRange_surjective _

theorem tensorSub_sq (V : ∀ i, (Y i).Cut)
    {f : ∀ i, X i ⟶ₒ Y i} (hf : ∀ i, (f i).map (U i) ≤ V i) :
    Sq (tensorSub U) (tensorSub V)
      (Hom.tensor (fun i => (f i).subMap _ _ (hf i)))
      ((Hom.tensor f).subMap _ _ (Hom.map_tensor_le_tensor hf)) := by
  apply Sq.of_apply
  intro x
  apply (tensor V).incl_injective
  simp
  rfl

theorem tensorSub_map_tensor (u : ∀ i, (U i).sub.Cut) :
    (tensorSub U).map (tensor u) =
      (tensor U).incl.comap (tensor fun i => (U i).incl.map (u i)) := by
  rw [← Hom.map_tensor, ← incl_comp_tensorSub, Hom.comp_map]
  exact (Hom.comap_map_of_injective (tensor U).incl_injective _).symm

/-- The quotient by the cross is the tensor of the quotients. -/
def crossManyQuotIso : (crossMany U).quot ≅ₒ Obj.tensor (fun i => (U i).quot) :=
  (Hom.tensor fun i => (U i).proj).quotIso (Hom.tensor_surjective fun i => (U i).proj_surjective) rfl

@[simp] theorem crossManyQuotIso_proj (x) :
    crossManyQuotIso U ((crossMany U).proj x) = Hom.tensor (fun i => (U i).proj) x :=
  Hom.quotIso_proj ..

@[simp] theorem crossManyQuotIso_comp_proj :
    (crossManyQuotIso U).hom ∘ₒ (crossMany U).proj = Hom.tensor (fun i => (U i).proj) :=
  Hom.ext (crossManyQuotIso_proj U)

theorem crossManyQuotIso_sq (V : ∀ i, (Y i).Cut)
    {f : ∀ i, X i ⟶ₒ Y i} (hf : ∀ i, (f i).map (U i) ≤ V i) :
    Sq (crossManyQuotIso U).hom (crossManyQuotIso V).hom
      ((Hom.tensor f).quotMap _ _ (Hom.map_crossMany_le_crossMany hf))
      (Hom.tensor fun i => (f i).quotMap _ _ (hf i)) := by
  apply Sq.of_apply
  intro y
  obtain ⟨x,rfl⟩ := (crossMany U).proj_surjective y
  simp
  rfl

theorem crossManyQuotIso_map_tensor (W : ∀ i, (X i).Cut) :
    (crossManyQuotIso U).hom.map ((crossMany U).proj.map (tensor W)) =
      tensor (fun i => (U i).proj.map (W i)) := by
  rw [← Hom.comp_map, crossManyQuotIso_comp_proj, Hom.map_tensor]

theorem crossManyQuotIso_map_crossMany (W : ∀ i, (X i).Cut) :
    (crossManyQuotIso U).hom.map ((crossMany U).proj.map (crossMany W)) =
      crossMany (fun i => (U i).proj.map (W i)) := by
  rw [← Hom.comp_map, crossManyQuotIso_comp_proj]
  exact Hom.map_crossMany_of_surjective (fun i => (U i).proj_surjective) _

end Cut

end Obj

end OAI.NumberTheory.ShaFiniteness.Stage
