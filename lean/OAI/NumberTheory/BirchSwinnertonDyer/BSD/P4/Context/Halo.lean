module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PackPool
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Clusters for simultaneous jet supports

When gauging individual residue boxes it is convenient to use
a horizontal Pool near one of the vertices: that is, within its fixed
countable cluster and avoiding all the (finitely many) used axes.

`C.campus S` is union of the clusters indexed by S. Cluster names
are themselves axis numbers by convenience, not necessarily located
in that cluster! `C.halo s` closes an axis set under clusters.
This is different from `spread`, which is applied by the model
after the axes for a computation are chosen.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context

open Cardinal

variable (C : Context)

noncomputable def kiosks : C.model.axes ≃ C.model.axes × ℕ :=
  Classical.choice <| Cardinal.eq.mp (by
    rw [mk_prod, mk_nat, lift_id, lift_id, mul_aleph0_eq (aleph0_le_mk _)])


@[expose] section

/-- Cluster of an axis. -/
def cluster (i : C.model.axes) : C.model.axes :=
  (C.kiosks i).1

def campus (S : Set C.model.axes) : Set ℝ :=
  {x | ∃ hx : x ∈ C.model.axes, C.cluster ⟨x,hx⟩ ∈ S}

/-- Clusters met by a set of axes. -/
def register (s : Set ℝ) : Set C.model.axes :=
  C.cluster '' (Subtype.val ⁻¹' s)

def halo (s : Set ℝ) : Set ℝ :=
  s ∪ C.campus (C.register s)

variable {C} {S T : Set C.model.axes} {s t : Set ℝ}

@[simp] theorem cluster_kiosks_symm (i : C.model.axes) (n) :
    C.cluster (C.kiosks.symm (i,n)) = i := by simp [cluster]

theorem campus_axes (C : Context) (S) : C.campus S ⊆ C.model.axes :=
  fun _ ⟨h,_⟩ => h

theorem mem_campus {x : ℝ} (hx : x ∈ C.model.axes) :
    x ∈ C.campus S ↔ C.cluster ⟨x,hx⟩ ∈ S :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨hx,h⟩⟩

@[simp] theorem coe_mem_campus (x : C.model.axes) :
    ↑x ∈ C.campus S ↔ C.cluster x ∈ S :=
  mem_campus x.2

theorem campus_mono (C : Context) : Monotone C.campus :=
  fun _ _ h _ ⟨hx,b⟩ => ⟨hx,h b⟩

theorem campus_disjoint (h : Disjoint S T) :
    Disjoint (C.campus S) (C.campus T) :=
  Set.disjoint_left.mpr fun _ ⟨_,a⟩ ⟨_,b⟩ => Set.disjoint_left.mp h a b


theorem campus_countable (h : S.Countable) : (C.campus S).Countable := by
  refine ((h.prod (Set.countable_univ (α := ℕ))).image
    (fun x ↦ (C.kiosks.symm x : ℝ))).mono ?_
  rintro x ⟨hx,b⟩
  refine ⟨C.kiosks ⟨x,hx⟩,⟨b, Set.mem_univ _⟩, ?_⟩
  simp

theorem campus_infinite (h : S.Nonempty) : (C.campus S).Infinite := by
  obtain ⟨x,hx⟩ := h
  let f : ℕ → ℝ := fun n ↦ (C.kiosks.symm (x,n) : ℝ)
  have inj : Function.Injective f :=
    fun _ _ h => (Prod.mk.inj (C.kiosks.symm.injective (Subtype.ext h))).2
  refine (Set.infinite_range_of_injective inj).mono ?_
  rintro _ ⟨n,rfl⟩
  simpa [f]

variable (C)

@[simp] theorem campus_empty : C.campus ∅ = ∅ := by ext; simp [campus]

@[simp] theorem campus_univ : C.campus Set.univ = C.model.axes := by ext; simp [campus]

theorem campus_union (S T) : C.campus (S ∪ T) = C.campus S ∪ C.campus T := by
  ext; simp [campus, exists_or]

theorem register_mono : Monotone C.register :=
  fun _ _ h => Set.image_mono (Set.preimage_mono h)

@[simp] theorem register_empty : C.register ∅ = ∅ := by simp [register]

theorem register_union (s t) :
    C.register (s ∪ t) = C.register s ∪ C.register t := by simp [register,Set.image_union]

theorem register_countable (h : s.Countable) : (C.register s).Countable :=
  (h.preimage Subtype.val_injective).image _


@[simp] theorem register_campus (S) : C.register (C.campus S) = S := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (coe_mem_campus x).mp hx
  · intro x hx
    refine ⟨C.kiosks.symm (x,0),?_,by simp⟩
    simpa

theorem subset_campus_register (h : s ⊆ C.model.axes) : s ⊆ C.campus (C.register s) :=
  fun x hx => ⟨h hx,⟨⟨x,h hx⟩,hx,rfl⟩⟩


theorem subset_halo (s) : s ⊆ C.halo s := Set.subset_union_left

theorem halo_mono : Monotone C.halo :=
  fun _ _ h => Set.union_subset_union h (C.campus_mono (C.register_mono h))

theorem halo_axes_of (h : s ⊆ C.model.axes) : C.halo s ⊆ C.model.axes :=
  Set.union_subset h (C.campus_axes _)

theorem halo_eq_campus (h : s ⊆ C.model.axes) :
    C.halo s = C.campus (C.register s) :=
  Set.union_eq_self_of_subset_left (C.subset_campus_register h)

theorem halo_countable (h : s.Countable) : (C.halo s).Countable :=
  h.union (campus_countable (C.register_countable h))

@[simp] theorem halo_empty : C.halo ∅ = ∅ := by simp [halo]

@[simp] theorem halo_campus (S) : C.halo (C.campus S) = C.campus S := by simp [halo]

theorem halo_union (s t) : C.halo (s ∪ t) = C.halo s ∪ C.halo t := by
  rw [halo,halo,halo,register_union,campus_union]
  ac_rfl


@[simp] theorem halo_axes : C.halo C.model.axes = C.model.axes :=
  (C.halo_axes_of le_rfl).antisymm (C.subset_halo _)

@[simp] theorem register_halo (s) : C.register (C.halo s) = C.register s := by
  rw [halo,register_union,register_campus,Set.union_self]

@[simp] theorem halo_halo (s) : C.halo (C.halo s) = C.halo s := by
  rw [halo,register_halo,halo,Set.union_eq_self_of_subset_right Set.subset_union_right]

theorem halo_infinite (h : s ⊆ C.model.axes) (ne : s.Nonempty) :
    (C.halo s).Infinite := by
  rw [C.halo_eq_campus h]
  obtain ⟨x,hx⟩ := ne
  exact campus_infinite ⟨_,⟨⟨x,h hx⟩,hx,rfl⟩⟩

theorem exists_pool_halo (h : s ⊆ C.model.axes) (ne : s.Nonempty) (fin : t.Finite) :
    ∃ P : Pool C, P.active ⊆ C.halo s ∧ Disjoint P.active t := by
  obtain ⟨P,q⟩ := Pool.exists_within C
    (Set.sdiff_subset.trans (C.halo_axes_of h)) ((C.halo_infinite h ne).sdiff fin)
  exact ⟨P,q.trans Set.sdiff_subset, Set.disjoint_left.mpr (fun _ h ↦ (q h).2)⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
