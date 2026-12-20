module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedDefs

/-!
# Marker index sets

Membership for all concrete forms of marks: positive cases by
`simp`, negatives by
`simp [h]` with
`h : M.Valid`. Also colors and equalities by
`simp [h]`.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Marks

open Finset

variable {d : ℕ} (M : Marks d)

section
variable (i : Fin d) (k : Fin 4) (j : Fin d) (l : Fin 4)

theorem mem_Ys {x} : x ∈ M.Ys ↔ ∃ i, M.Y i = x := by simp [Ys]
theorem mem_Zs {x} : x ∈ M.Zs ↔ ∃ i, M.Z i = x := by simp [Zs]
theorem mem_refs {x} : x ∈ M.refs ↔ ∃ i k, M.mu i k = x := by
  simp [refs]

@[simp] theorem Zs_subset_markers : M.Zs ⊆ M.markers :=
  subset_union_right

@[simp] theorem Ys_subset_markers : M.Ys ⊆ M.markers :=
  subset_union_left

@[simp] theorem refs_subset_free : M.refs ⊆ M.free :=
  subset_union_right

@[simp] theorem free_subset_all : M.free ⊆ M.all :=
  subset_union_right

@[simp] theorem markers_subset_all : M.markers ⊆ M.all :=
  subset_union_left

@[simp] theorem refs_subset_all : M.refs ⊆ M.all :=
  M.refs_subset_free.trans M.free_subset_all

@[simp] theorem Zs_subset_all : M.Zs ⊆ M.all :=
  M.Zs_subset_markers.trans M.markers_subset_all

@[simp] theorem Ys_subset_all : M.Ys ⊆ M.all :=
  M.Ys_subset_markers.trans M.markers_subset_all

@[simp] theorem Y_mem_Ys : M.Y i ∈ M.Ys :=
  (M.mem_Ys).mpr ⟨i, rfl⟩

@[simp] theorem Y_mem_markers : M.Y i ∈ M.markers :=
  M.Ys_subset_markers (M.Y_mem_Ys i)

@[simp] theorem Y_mem_all : M.Y i ∈ M.all :=
  M.markers_subset_all (M.Y_mem_markers i)

@[simp] theorem Z_mem_Zs : M.Z i ∈ M.Zs :=
  (M.mem_Zs).mpr ⟨i, rfl⟩

@[simp] theorem Z_mem_markers : M.Z i ∈ M.markers :=
  M.Zs_subset_markers (M.Z_mem_Zs i)

@[simp] theorem Z_mem_all : M.Z i ∈ M.all :=
  M.markers_subset_all (M.Z_mem_markers i)

@[simp] theorem vl_mem_free : M.vl ∈ M.free :=
  mem_union_left _ (mem_singleton_self _)

@[simp] theorem vl_mem_all : M.vl ∈ M.all :=
  M.free_subset_all (M.vl_mem_free)

@[simp] theorem mu_mem_refs : M.mu i k ∈ M.refs :=
  (M.mem_refs).mpr ⟨i, k, rfl⟩

@[simp] theorem mu_mem_free : M.mu i k ∈ M.free :=
  M.refs_subset_free (M.mu_mem_refs i k)

@[simp] theorem mu_mem_all : M.mu i k ∈ M.all :=
  M.free_subset_all (M.mu_mem_free i k)

@[simp] theorem vr_mem_refs : M.vr i ∈ M.refs :=
  (M.mem_refs).mpr ⟨i, 0, rfl⟩

@[simp] theorem vr_mem_free : M.vr i ∈ M.free :=
  M.refs_subset_free (M.vr_mem_refs i)

@[simp] theorem vr_mem_all : M.vr i ∈ M.all :=
  M.free_subset_all (M.vr_mem_free i)

end

namespace Valid

variable {M} (h : M.Valid) (i : Fin d) (k : Fin 4) (j : Fin d) (l : Fin 4)
include h

@[simp] theorem color_Y : OAI.NumberTheory.BSD.RADCOM.color (M.Y i) = .E :=
  h.color _ (M.Y_mem_all i)

@[simp] theorem color_Z : OAI.NumberTheory.BSD.RADCOM.color (M.Z i) = .E :=
  h.color _ (M.Z_mem_all i)

@[simp] theorem color_vl : OAI.NumberTheory.BSD.RADCOM.color (M.vl) = .E :=
  h.color _ (M.vl_mem_all)

@[simp] theorem color_mu : OAI.NumberTheory.BSD.RADCOM.color (M.mu i k) = .E :=
  h.color _ (M.mu_mem_all i k)

@[simp] theorem color_vr : OAI.NumberTheory.BSD.RADCOM.color (M.vr i) = .E :=
  h.color _ (M.vr_mem_all i)

@[simp] theorem vl_notMem_refs : M.vl ∉ M.refs :=
  h.notMem

@[simp] theorem markers_disjoint_free : Disjoint M.markers M.free :=
  h.disjoint

@[simp] theorem free_disjoint_markers : Disjoint M.free M.markers :=
  h.markers_disjoint_free.symm

@[simp] theorem refs_disjoint_markers : Disjoint M.refs M.markers :=
  h.free_disjoint_markers.mono_left M.refs_subset_free

@[simp] theorem markers_disjoint_refs : Disjoint M.markers M.refs :=
  h.refs_disjoint_markers.symm

@[simp] theorem Zs_disjoint_free : Disjoint M.Zs M.free :=
  h.markers_disjoint_free.mono_left M.Zs_subset_markers

@[simp] theorem free_disjoint_Zs : Disjoint M.free M.Zs :=
  h.Zs_disjoint_free.symm

@[simp] theorem Zs_disjoint_refs : Disjoint M.Zs M.refs :=
  h.markers_disjoint_refs.mono_left M.Zs_subset_markers

@[simp] theorem refs_disjoint_Zs : Disjoint M.refs M.Zs :=
  h.Zs_disjoint_refs.symm

@[simp] theorem Ys_disjoint_free : Disjoint M.Ys M.free :=
  h.markers_disjoint_free.mono_left M.Ys_subset_markers

@[simp] theorem free_disjoint_Ys : Disjoint M.free M.Ys :=
  h.Ys_disjoint_free.symm

@[simp] theorem Ys_disjoint_refs : Disjoint M.Ys M.refs :=
  h.markers_disjoint_refs.mono_left M.Ys_subset_markers

@[simp] theorem refs_disjoint_Ys : Disjoint M.refs M.Ys :=
  h.Ys_disjoint_refs.symm

@[simp] theorem Ys_disjoint_Zs : Disjoint M.Ys M.Zs :=
  h.yz

@[simp] theorem Zs_disjoint_Ys : Disjoint M.Zs M.Ys :=
  h.Ys_disjoint_Zs.symm

@[simp] theorem Y_notMem_free : M.Y i ∉ M.free :=
  disjoint_left.mp h.Ys_disjoint_free (M.Y_mem_Ys i)

@[simp] theorem Y_notMem_refs : M.Y i ∉ M.refs :=
  disjoint_left.mp h.Ys_disjoint_refs (M.Y_mem_Ys i)

@[simp] theorem Y_notMem_Zs : M.Y i ∉ M.Zs :=
  disjoint_left.mp h.Ys_disjoint_Zs (M.Y_mem_Ys i)

@[simp] theorem Z_notMem_free : M.Z i ∉ M.free :=
  disjoint_left.mp h.Zs_disjoint_free (M.Z_mem_Zs i)

@[simp] theorem Z_notMem_refs : M.Z i ∉ M.refs :=
  disjoint_left.mp h.Zs_disjoint_refs (M.Z_mem_Zs i)

@[simp] theorem Z_notMem_Ys : M.Z i ∉ M.Ys :=
  disjoint_left.mp h.Zs_disjoint_Ys (M.Z_mem_Zs i)

@[simp] theorem vl_notMem_markers : M.vl ∉ M.markers :=
  disjoint_left.mp h.free_disjoint_markers (M.vl_mem_free)

@[simp] theorem vl_notMem_Zs : M.vl ∉ M.Zs :=
  disjoint_left.mp h.free_disjoint_Zs (M.vl_mem_free)

@[simp] theorem vl_notMem_Ys : M.vl ∉ M.Ys :=
  disjoint_left.mp h.free_disjoint_Ys (M.vl_mem_free)

@[simp] theorem mu_notMem_markers : M.mu i k ∉ M.markers :=
  disjoint_left.mp h.refs_disjoint_markers (M.mu_mem_refs i k)

@[simp] theorem mu_notMem_Zs : M.mu i k ∉ M.Zs :=
  disjoint_left.mp h.refs_disjoint_Zs (M.mu_mem_refs i k)

@[simp] theorem mu_notMem_Ys : M.mu i k ∉ M.Ys :=
  disjoint_left.mp h.refs_disjoint_Ys (M.mu_mem_refs i k)

@[simp] theorem vr_notMem_markers : M.vr i ∉ M.markers :=
  disjoint_left.mp h.refs_disjoint_markers (M.vr_mem_refs i)

@[simp] theorem vr_notMem_Zs : M.vr i ∉ M.Zs :=
  disjoint_left.mp h.refs_disjoint_Zs (M.vr_mem_refs i)

@[simp] theorem vr_notMem_Ys : M.vr i ∉ M.Ys :=
  disjoint_left.mp h.refs_disjoint_Ys (M.vr_mem_refs i)

@[simp] theorem Y_ne_Z : M.Y i ≠ M.Z j :=
  fun e => h.Y_notMem_Zs i (e.symm ▸ M.Z_mem_Zs j)

@[simp] theorem Y_ne_vl : M.Y i ≠ M.vl :=
  fun e => h.Y_notMem_free i (e.symm ▸ M.vl_mem_free)

@[simp] theorem Y_ne_mu : M.Y i ≠ M.mu j l :=
  fun e => h.Y_notMem_refs i (e.symm ▸ M.mu_mem_refs j l)

@[simp] theorem Y_ne_vr : M.Y i ≠ M.vr j :=
  fun e => h.Y_notMem_refs i (e.symm ▸ M.vr_mem_refs j)

@[simp] theorem Z_ne_Y : M.Z i ≠ M.Y j :=
  fun e => h.Z_notMem_Ys i (e.symm ▸ M.Y_mem_Ys j)

@[simp] theorem Z_ne_vl : M.Z i ≠ M.vl :=
  fun e => h.Z_notMem_free i (e.symm ▸ M.vl_mem_free)

@[simp] theorem Z_ne_mu : M.Z i ≠ M.mu j l :=
  fun e => h.Z_notMem_refs i (e.symm ▸ M.mu_mem_refs j l)

@[simp] theorem Z_ne_vr : M.Z i ≠ M.vr j :=
  fun e => h.Z_notMem_refs i (e.symm ▸ M.vr_mem_refs j)

@[simp] theorem vl_ne_Y : M.vl ≠ M.Y j :=
  fun e => h.vl_notMem_Ys (e.symm ▸ M.Y_mem_Ys j)

@[simp] theorem vl_ne_Z : M.vl ≠ M.Z j :=
  fun e => h.vl_notMem_Zs (e.symm ▸ M.Z_mem_Zs j)

@[simp] theorem vl_ne_mu : M.vl ≠ M.mu j l :=
  fun e => h.vl_notMem_refs (e.symm ▸ M.mu_mem_refs j l)

@[simp] theorem vl_ne_vr : M.vl ≠ M.vr j :=
  fun e => h.vl_notMem_refs (e.symm ▸ M.vr_mem_refs j)

@[simp] theorem mu_ne_Y : M.mu i k ≠ M.Y j :=
  fun e => h.mu_notMem_Ys i k (e.symm ▸ M.Y_mem_Ys j)

@[simp] theorem mu_ne_Z : M.mu i k ≠ M.Z j :=
  fun e => h.mu_notMem_Zs i k (e.symm ▸ M.Z_mem_Zs j)

@[simp] theorem mu_ne_vl : M.mu i k ≠ M.vl :=
  fun e => h.vl_notMem_refs (e ▸ M.mu_mem_refs i k)

@[simp] theorem vr_ne_Y : M.vr i ≠ M.Y j :=
  fun e => h.vr_notMem_Ys i (e.symm ▸ M.Y_mem_Ys j)

@[simp] theorem vr_ne_Z : M.vr i ≠ M.Z j :=
  fun e => h.vr_notMem_Zs i (e.symm ▸ M.Z_mem_Zs j)

@[simp] theorem vr_ne_vl : M.vr i ≠ M.vl :=
  fun e => h.vl_notMem_refs (e ▸ M.vr_mem_refs i)

@[simp] theorem Y_inj : M.Y i = M.Y j ↔ i = j :=
  h.y.eq_iff

@[simp] theorem Z_inj : M.Z i = M.Z j ↔ i = j :=
  h.z.eq_iff

@[simp] theorem mu_inj : M.mu i k = M.mu j l ↔ i = j ∧ k = l :=
  (h.mu.eq_iff (a := (i,k)) (b := (j,l))).trans (by simp)

@[simp] theorem vr_inj : M.vr i = M.vr j ↔ i = j :=
  by simp [vr, h]

@[simp] theorem vr_eq_mu : M.vr i = M.mu j k ↔ i = j ∧ 0 = k :=
  by simp [vr, h]

@[simp] theorem mu_eq_vr : M.mu i k = M.vr j ↔ i = j ∧ k = 0 :=
  by simp [vr, h]

end Valid
end OAI.NumberTheory.BSD.RADCOM.C13.Marks
