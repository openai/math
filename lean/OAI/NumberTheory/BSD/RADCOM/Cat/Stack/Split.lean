module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box

/-! Split cuts in a stack. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


namespace Stack
open Arr

variable [Finite ι] {s t : C.Stack ι} {U V : C.Cut}

/-- A cut on the total object which splits (is a direct sum of cuts on the parts). -/
def Split (s : C.Stack ι) (U : C.Cut) : Prop :=
  s.box (fun i => (s.pr i).map U) = U

theorem Split.box_eq (h : s.Split U) : s.box (fun i => (s.pr i).map U) = U := h

theorem Split.le_full (h : s.Split U) : U ≤ s.total.full := by
  rw [← h.box_eq]
  exact s.box_le_full _

theorem split_box (s : C.Stack ι) (W : ι → C.Cut) : s.Split (s.box W) := by
  rw [Split]
  simp only [map_pr_box', box_inf_full]

theorem split_iff_box : s.Split U ↔ ∃ W, s.box W = U :=
  ⟨fun h => ⟨_, h.box_eq⟩, by rintro ⟨_, rfl⟩; apply split_box⟩

theorem Split.comap_inc (h : s.Split U) (i : ι) :
    (s.inc i).comap U = (s.pr i).map U := by
  obtain ⟨_, rfl⟩ := split_iff_box.mp h
  rw [comap_inc_box', map_pr_box']

theorem Split.box_comap (h : s.Split U) : s.box (fun i => (s.inc i).comap U) = U := by
  simp only [h.comap_inc]
  exact h.box_eq

theorem Split.project (h : s.Split U) (i : ι) : (s.inc i ⊚ s.pr i).map U ≤ U := by
  rw [map_comp]
  exact s.box_le_iff.mp h.box_eq.le i

theorem split_iff_project (h : U ≤ s.total.full) :
    s.Split U ↔ ∀ i, (s.inc i ⊚ s.pr i).map U ≤ U := by
  simp only [map_comp]
  rw [Split, le_antisymm_iff, box_le_iff, le_box_iff s h]
  simp only [le_refl, implies_true, and_true]

theorem split_full (s : C.Stack ι) : s.Split s.total.full := split_iff_box.mpr ⟨_, s.box_full⟩
theorem split_bot (s : C.Stack ι) : s.Split ⊥ := split_iff_box.mpr ⟨_, s.box_bot⟩

theorem Split.inf (hu : s.Split U) (hv : s.Split V) : s.Split (U ⊓ V) := by
  rw [← hu.box_eq, ← hv.box_eq, ← box_inf]
  apply split_box

theorem Split.sup (hu : s.Split U) (hv : s.Split V) : s.Split (U ⊔ V) := by
  rw [← hu.box_eq, ← hv.box_eq, ← box_sup]
  apply split_box

theorem Split.le_iff (hv : s.Split V) (hu : U ≤ s.total.full) :
    U ≤ V ↔ ∀ i, (s.pr i).map U ≤ (s.pr i).map V := by
  rw [← s.le_box_iff hu, hv.box_eq]

theorem Split.eq_iff (hu : s.Split U) (hv : s.Split V) :
    U = V ↔ ∀ i, (s.pr i).map U = (s.pr i).map V :=
  ⟨by rintro rfl; intro; rfl, fun h => by rw [← hu.box_eq, ← hv.box_eq]; simp only [h]⟩

theorem Split.map_diag (hu : s.Split U) (t : C.Stack ι)
    {f : ι → C.Arr} (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    t.Split ((s.diag t f).map U) := by
  rw [← hu.box_eq, map_diag_box s t hf]
  apply split_box

theorem Split.comap_diag (ht : t.Split U) (s : C.Stack ι)
    {f : ι → C.Arr} (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    s.Split ((s.diag t f).comap U) := by
  rw [← ht.box_eq, comap_diag_box s t hf]
  apply split_box

theorem split_reindex_iff [Finite κ] (e : κ ≃ ι) :
    (s.reindex e).Split U ↔ s.Split U := by
  simp only [Split, reindex_pr]
  rw [reindex_box s e (fun i => (s.pr i).map U)]

theorem split_map_inc (s : C.Stack ι) (i : ι) (U : C.Cut) :
    s.Split ((s.inc i).map U) := split_iff_box.mpr ⟨_, s.box_single i U⟩

theorem split_im_inc (s : C.Stack ι) (i : ι) : s.Split (s.inc i).im :=
  s.split_map_inc i _

end Stack

end OAI.NumberTheory.BSD.RADCOM.Sheet
