module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Harp
public import OAI.LieTheory.Langlands.RootAPI

/-!
# Elementary chamber facts
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function Classical
open scoped RealInnerProductSpace
open Complex (I)
open LinearAlgebra.Langlands.Complexif

variable {G : Type} [Group G] [TopologicalSpace G]
  {T : SubTor G} {C : T.Chamber}

theorem note_pos (a : strings C) : a.val ∈ C.pos :=
  C.simple_subset a.property

theorem note_root (a : strings C) : a.val ∈ T.roots :=
  C.pos_subset (note_pos a)

variable [IsCompactLie G] [RootGeometry.{0}]

theorem note_nonzero (a : strings C) : a.val ≠ 0 :=
  (T.mem_roots.mp (note_root a)).1

theorem note_two (a : strings C) : ⟪a.val,T.coroot a⟫ = 2 := by
  rw [SubTor.coroot,real_inner_smul_right,div_mul_cancel₀]
  exact (real_inner_self_pos.mpr (note_nonzero a)).ne'

/-- Subtracting a simple from a positive root, if a root, stays positive. -/
theorem sub_note {b} (hb : b ∈ C.pos) (a : strings C) (h : b - a.val ∈ T.roots) :
    b - a.val ∈ C.pos := by
  refine (C.pos_or_neg h).resolve_right (fun hn => ?_)
  exact (Finset.mem_filter.mp a.property).2 ⟨b,hb,_,hn,by abel⟩

theorem diff_note (a b : strings C) : a.val - b.val ∉ T.roots := by
  intro h
  exact (Finset.mem_filter.mp a.property).2
    ⟨_,sub_note (note_pos a) b h,_,note_pos b,by abel⟩

theorem pos_note (hT : T.IsMax) {b} (hb : b ∈ C.pos) :
    ∃ a : strings C, 0 < ⟪b,T.coroot a⟫ := by
  by_contra! hn
  have d : C.Dominant (-b) := (C.dominant_iff hT).mpr fun a ha => by
    rw [real_inner_comm,inner_neg_left]
    exact neg_nonneg.mpr (hn ⟨a,ha⟩)
  have h := d b hb
  rw [inner_neg_right] at h
  exact (real_inner_self_pos.mpr (T.mem_roots.mp (C.pos_subset hb)).1).not_ge
    (neg_nonneg.mp h)

/-- All root-space vectors have root or zero weight. -/
theorem root_or_zero {b} (w : Alg G) (hw : w ∈ T.rootSpace b) (nz : w ≠ 0) :
    b = 0 ∨ b ∈ T.roots :=
  or_iff_not_imp_left.mpr fun h => T.mem_roots.mpr
    ⟨h,fun he => nz (by rwa [he] at hw)⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
