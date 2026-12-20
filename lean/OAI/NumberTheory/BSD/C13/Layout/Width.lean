module

public import OAI.NumberTheory.BSD.C13.Layout.Paste
public import OAI.NumberTheory.BSD.C13.Page
public import OAI.NumberTheory.BSD.C13.Frame.Blocks
public import OAI.NumberTheory.BSD.C15.Mixed.ShapeMore
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Width

import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.AG.Widths.Scale

/-!
# Layout widths at centers

Validity and positivity of widths, relation to diagonal coordinates,
splitting of the total layout including two sets of references.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C13

section Vertical
variable (X : Case) {d : ℕ}

theorem vShift_centers (t : Fin d → ℚ) : (vSplit X d).Centers (vShift X t) := by
  intro j hj
  obtain ⟨i, rfl⟩ := (mem_yScope X).mp hj
  rw [vShift_y]
  exact ((vSplit X d).good_axis_u (by rw [vSplit_u]; exact Finset.mem_singleton_self _)).qsmul _

theorem vWidth_good (a t : Fin d → ℚ) : GoodWidthIn (vScope X d) (vWidth X a t) := by
  rw [vWidth_eq]
  exact (vShift_centers X t).good _

theorem vWidth_mm (a t : Fin d → ℚ) : (vSplit X d).mm (vWidth X a t) = vWidth X a 0 := by
  rw [vWidth_eq, (vShift_centers X t).mm, vWidth_zero_eq]

theorem vWidth_pos {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) (t : Fin d → ℚ) :
    (vSplit X d).pos (vWidth X a t) := by
  rw [vWidth_eq]
  exact ((vPositive_iff X a).mpr ha).pos_center (vShift_centers X t)

theorem vWidth_nonneg {a : Fin d → ℚ} (ha : ∀ i, 0 ≤ a i) (t : Fin d → ℚ) :
    0 ≤ vWidth X a t := by
  rw [vWidth_eq]
  apply (vShift_centers X t).nonneg
  intro j hj
  obtain ⟨i, rfl⟩ := (mem_yScope X).mp hj
  simpa using ha i

theorem vWidth_marker (a : Fin d → ℚ) : GoodWidthIn (yScope X d) (vWidth X a 0) := by
  rw [vWidth_zero_eq]
  exact (vSplit X d).good_diag_m _

theorem vWidth_pd {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) : (vWidth X a 0).PD (yScope X d) := by
  rw [vWidth_zero_eq]
  exact ((vPositive_iff X a).mpr ha).pd

theorem vWidth_diagW (a : Fin d → ℚ) :
    vWidth X a 0 = diagW (a ∘ yEquiv X d) := by
  unfold diagW
  rw [← (yEquiv X d).symm.sum_comp]
  simp [vWidth, Axis.w]

end Vertical

namespace Layout
variable {X : Case} {d : ℕ} (L : Layout X d)
open BSD.Mixed

/-! ## Basic horizontal part (with real labels) -/

theorem hShift_centers (t : Fin d → ℚ) : L.hSplit.Centers (L.hShift t) := by
  intro j hj
  obtain ⟨i, rfl⟩ := L.mem_zScope.mp hj
  rw [hShift_z]
  exact (L.hSplit.good_axis_u (by rw [hSplit_u]; exact L.mu_mem _)).qsmul _

theorem hWidth_good (a t : Fin d → ℚ) : GoodWidthIn L.hScope (L.hWidth a t) := by
  rw [hWidth_center]
  exact (L.hShift_centers t).good _

theorem hWidth_mm (a t : Fin d → ℚ) : L.hSplit.mm (L.hWidth a t) = L.hWidth a 0 := by
  rw [hWidth_center, (L.hShift_centers t).mm, hWidth_zero_eq]

theorem hWidth_pos {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) (t : Fin d → ℚ) :
    L.hSplit.pos (L.hWidth a t) := by
  rw [hWidth_center]
  exact ((L.hPositive_iff a).mpr ha).pos_center (L.hShift_centers t)

theorem hWidth_nonneg {a : Fin d → ℚ} (ha : ∀ i, 0 ≤ a i) (t : Fin d → ℚ) :
    0 ≤ L.hWidth a t := by
  rw [hWidth_center]
  apply (L.hShift_centers t).nonneg
  intro j hj
  obtain ⟨i, rfl⟩ := L.mem_zScope.mp hj
  simpa using ha i

theorem hWidth_marker (a : Fin d → ℚ) : GoodWidthIn L.zScope (L.hWidth a 0) := by
  rw [hWidth_zero_eq]
  exact L.hSplit.good_diag_m _

theorem hWidth_pd {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) : (L.hWidth a 0).PD L.zScope := by
  rw [hWidth_zero_eq]
  exact ((L.hPositive_iff a).mpr ha).pd

theorem hWidth_diagW (a : Fin d → ℚ) :
    L.hWidth a 0 = diagW (a ∘ L.zEquiv) := by
  unfold diagW
  rw [← L.zEquiv.symm.sum_comp]
  simp [hWidth_eq, Axis.w]

theorem hFrame : Frame L.zScope L.muScope := ⟨L.parts_h.disj, L.h_uniform⟩

theorem shape_valid (c t : Fin d → ℚ) : (L.shape c t).Valid :=
  ⟨L.hFrame, L.hWidth_good c t⟩

theorem shape_marker (c t : Fin d → ℚ) : (L.shape c t).marker = L.hWidth c 0 :=
  ((L.shape_valid c t).split_mm).symm.trans (L.hWidth_mm ..)

theorem shape_good {c : Fin d → ℚ} (hc : ∀ i, 0 < c i) (t : Fin d → ℚ) :
    (L.shape c t).Good :=
  (L.shape_valid c t).split_pos.mp (L.hWidth_pos hc t)

theorem shape_center {c : Fin d → ℚ} (hc : ∀ i, 0 < c i) (t : Fin d → ℚ) :
    (L.shape c t).Center (L.hPaste c) (L.hShift t) 0 :=
  (L.shape_valid c t).center ((L.hPositive_iff _).mpr hc)
    (L.hShift_centers t) .zero (by rw [add_zero]; exact L.hWidth_center ..)

theorem shape_pure (c : Fin d → ℚ) : (L.shape c 0).Pure (L.hWidth c 0) 0 :=
  ⟨L.hFrame, L.hWidth_marker _, .zero, (add_zero _).symm⟩

/-! ## Side: horizontal with full references -/

def side : Scope := L.zScope ∪ L.refs

theorem parts_side : FParts₂ L.zScope L.refs L.side :=
  .of_disjoint ((L.parts_stage.assoc L.parts_total).1.disj.symm)

theorem parts_total_side : FParts₂ (vScope X d) L.side L.total := by
  rw [side, Finset.union_comm]
  exact (L.parts_stage.assoc L.parts_total).2

theorem side_uniform : Uniform L.side .E := L.total_uniform.mono L.parts_total_side.right

theorem parts_side' : FParts₂ L.hScope L.extraScope L.side :=
  ⟨L.disjoint_extra_h.symm, Finset.union_assoc ..⟩

theorem sideFrame : Frame L.zScope L.refs := ⟨L.parts_side.disj, L.side_uniform⟩

def sideSplit : Split L.side := L.sideFrame.split

theorem sideSplit_m : L.sideSplit.m = L.zScope := rfl
theorem sideSplit_u : L.sideSplit.u = L.refs := L.sideFrame.split_u

theorem split_side' :
    Split.Parts₂ L.hSplit (.allU _ L.extra_uniform) L.sideSplit :=
  ⟨L.parts_side', ⟨le_rfl, by rw [hSplit_u, sideSplit_u]; exact L.parts_refs.left⟩,
    L.sideSplit.allU_sub (by rw [sideSplit_u]; exact L.parts_refs.right)⟩

theorem side_diag (a : Axis → ℚ) :
    L.sideSplit.diag a = L.hWidth (a ∘ L.z) 0 := L.h_diag a

theorem side_centers (t : Fin d → ℚ) : L.sideSplit.Centers (L.hShift t) :=
  fun i hi => (L.hShift_centers t i hi).mono L.split_side'.left_sub.u

theorem side_width_good (c t : Fin d → ℚ) : GoodWidthIn L.side (L.hWidth c t) :=
  (L.hWidth_good c t).mono L.parts_side'.left

theorem side_width_pos {c : Fin d → ℚ} (hc : ∀ i, 0 < c i) (t : Fin d → ℚ) :
    L.sideSplit.pos (L.hWidth c t) :=
  ⟨L.side_width_good .., (L.hWidth_pos hc t).pd⟩

def sideShape (c t : Fin d → ℚ) : Shape := ⟨L.zScope, L.refs, L.hWidth c t⟩

theorem sideShape_valid (c t : Fin d → ℚ) : (L.sideShape c t).Valid :=
  ⟨L.sideFrame, L.side_width_good c t⟩

theorem sideShape_marker (c t : Fin d → ℚ) : (L.sideShape c t).marker = L.hWidth c 0 :=
  ((L.sideShape_valid c t).split_mm).symm.trans (L.hWidth_mm ..)

theorem sideShape_good {c : Fin d → ℚ} (hc : ∀ i, 0 < c i) (t : Fin d → ℚ) :
    (L.sideShape c t).Good :=
  (L.sideShape_valid c t).split_pos.mp (L.side_width_pos hc t)

theorem sideShape_center {c : Fin d → ℚ} (hc : ∀ i, 0 < c i) (t : Fin d → ℚ) :
    (L.sideShape c t).Center (L.hPaste c) (L.hShift t) 0 :=
  (L.sideShape_valid c t).center ((L.hPositive_iff _).mpr hc)
    (L.side_centers t) .zero (by rw [add_zero]; exact L.hWidth_center ..)

theorem sideShape_pure (c : Fin d → ℚ) : (L.sideShape c 0).Pure (L.hWidth c 0) 0 :=
  ⟨L.sideFrame, L.hWidth_marker _, .zero, (add_zero _).symm⟩

def extraShape : Shape := ⟨∅, L.extraScope, 0⟩

theorem extraShape_pure : L.extraShape.Pure 0 0 :=
  ⟨⟨by simp [extraShape], by simpa [extraShape] using L.extra_uniform⟩,
    .zero, .zero, (add_zero _).symm⟩

theorem extraShape_good : L.extraShape.Good := by
  apply L.extraShape_pure.split_pos.mp
  exact Split.inTail_of_empty _ rfl .zero

theorem sideShape_join (c t : Fin d → ℚ) :
    (L.shape c t).Join L.extraShape (L.sideShape c t) := by
  refine ⟨L.shape_valid .., L.extraShape_pure.valid, ?_,
    Shape.ext (Finset.union_empty _) rfl (add_zero _)⟩
  change Disjoint L.hScope (∅ ∪ L.extraScope)
  rw [Finset.empty_union]
  exact L.disjoint_extra_h.symm

/-! ## Splits of the total layout -/

theorem split_stage : Split.Parts₂ (vSplit X d) (.allU _ L.refs_uniform) L.stageSplit :=
  ⟨L.parts_stage, ⟨le_rfl, by rw [vSplit_u, stageSplit_u]; exact L.parts_free.left⟩,
    L.stageSplit.allU_sub (by rw [stageSplit_u]; exact L.parts_free.right)⟩

theorem extends_total : L.stageSplit.Extends L.totalSplit L.zScope :=
  ⟨L.parts_total, L.totalSplit_u.trans L.stageSplit_u.symm⟩

theorem split_total_side : Split.Parts₂ (vSplit X d) L.sideSplit L.totalSplit :=
  ⟨L.parts_total_side, L.split_stage.left_sub.trans L.extends_total.sub,
    ⟨L.parts_markers.right, by rw [sideSplit_u, totalSplit_u]; exact L.parts_free.right⟩⟩

theorem total_diag_center (b : Axis → ℚ) :
    L.totalSplit.diag b = L.pairs.center (b ∘ y X) (b ∘ L.z) 0 := by
  rw [L.center_eq, L.total_diag, v_diag, L.h_diag]

end Layout

section Page

variable (X : Case) (dir : Fin X.a)
  {d : ℕ} (z : Fin d ↪ ℕ) (t : Fin d → ℚ)

theorem page_valid (c : ℚ) : (page X dir z t c).Valid :=
  (⟨dir, z⟩ : Layout X d).shape_valid ..

theorem page_good {c : ℚ} (hc : 0 < c) : (page X dir z t c).Good :=
  (⟨dir, z⟩ : Layout X d).shape_good (fun _ => hc) _

theorem page_mem (c : ℚ) (i : Fin d) :
    (BSD.Mixed.slot X dir (z i)).z ∈ (page X dir z t c).z :=
  (⟨dir, z⟩ : Layout X d).z_mem i

end Page
end OAI.NumberTheory.BSD.C13
