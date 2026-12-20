module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Draw
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic

/-!
# Axis layout for a batch

Separate axis sets for the literals, tests and active vertical probes;
support separation calculus and the basepoint widths.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Eul

/-- All axes claimed by the draws. -/
def region (D : Finset Draw) := D.biUnion Draw.supp

/-- Active vertical axes. -/
def eyes (D : Finset Draw) := D.image Draw.y

/-- Horizontal literal axes. -/
def legs (D : Finset Draw) := D.image Draw.z

/-- Test edges. -/
def edges (D : Finset Draw) := D.biUnion Draw.tests

/-- Test axes. -/
abbrev pins (D : Finset Draw) := footprint (edges D)

/-- Base literal width. -/
def scan (D : Finset Draw) : HMat ℕ :=
  ∑ t ∈ D, t.w.c • HMat.diagId {t.z}

/-- Axes of joint literal and vertical pencil. -/
abbrev fieldAxes (s : Finset ℕ) (D : Finset Draw) := s ∪ legs D

/-- Axes after adjoining tests. -/
abbrev allAxes (s : Finset ℕ) (D : Finset Draw) := fieldAxes s D ∪ pins D

/-- Widths of trial basepoint. -/
abbrev fieldBase (A : HMat ℕ) (D : Finset Draw) := A + scan D
abbrev pinBase (D : Finset Draw) := HMat.diagId (pins D)
abbrev batchBase (A : HMat ℕ) (D : Finset Draw) := fieldBase A D + pinBase D

variable {S D : Finset Draw} {t u : Draw} {i : ℕ}

@[simp] theorem region_empty : region ∅ = ∅ := by simp [region]
@[simp] theorem region_singleton : region {t} = t.supp := by simp [region]
theorem region_union : region (S ∪ D) = region S ∪ region D := Finset.union_biUnion
theorem region_mono (h : S ⊆ D) : region S ⊆ region D :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

@[simp] theorem eyes_empty : eyes ∅ = ∅ := by simp [eyes]
@[simp] theorem eyes_singleton : eyes {t} = {t.y} := by simp [eyes]
theorem eyes_union : eyes (S ∪ D) = eyes S ∪ eyes D := Finset.image_union ..
theorem eyes_mono (h : S ⊆ D) : eyes S ⊆ eyes D :=
  Finset.image_subset_image h

@[simp] theorem legs_empty : legs ∅ = ∅ := by simp [legs]
@[simp] theorem legs_singleton : legs {t} = {t.z} := by simp [legs]
theorem legs_union : legs (S ∪ D) = legs S ∪ legs D := Finset.image_union ..
theorem legs_mono (h : S ⊆ D) : legs S ⊆ legs D :=
  Finset.image_subset_image h

@[simp] theorem edges_empty : edges ∅ = ∅ := by simp [edges]
@[simp] theorem edges_singleton : edges {t} = t.tests := by simp [edges]
theorem edges_union : edges (S ∪ D) = edges S ∪ edges D := Finset.union_biUnion
theorem edges_mono (h : S ⊆ D) : edges S ⊆ edges D :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

@[simp] theorem pins_empty : pins ∅ = ∅ := by simp [pins]
@[simp] theorem pins_singleton : pins {t} = footprint t.tests := by simp [pins]
theorem pins_union : pins (S ∪ D) = pins S ∪ pins D := by simp [pins, edges_union]
theorem pins_mono (h : S ⊆ D) : pins S ⊆ pins D :=
  footprint_mono (edges_mono h)

theorem mem_pins : i ∈ pins D ↔ ∃ t ∈ D, i ∈ footprint t.tests := by
  simp [pins, edges, footprint, Finset.biUnion_biUnion]

theorem in_pins (ht : t ∈ D) : footprint t.tests ⊆ pins D :=
  fun _ hi => mem_pins.mpr ⟨t,ht,hi⟩

theorem in_edges (ht : t ∈ D) : t.tests ⊆ edges D :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨t,ht,hi⟩

theorem in_region (ht : t ∈ D) : t.supp ⊆ region D :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨t,ht,hi⟩

theorem in_eyes (ht : t ∈ D) : t.y ∈ eyes D := Finset.mem_image_of_mem _ ht
theorem in_legs (ht : t ∈ D) : t.z ∈ legs D := Finset.mem_image_of_mem _ ht

theorem eyes_region : eyes D ⊆ region D := by
  intro i hi
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
  exact in_region ht t.y_supp

theorem legs_region : legs D ⊆ region D := by
  intro i hi
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
  exact in_region ht t.z_supp

theorem Draw.test_supp (t : Draw) : footprint t.tests ⊆ t.supp :=
  t.footprint_extra.trans t.extra_supp

theorem pins_region : pins D ⊆ region D := by
  intro i hi
  obtain ⟨t,ht,hi⟩ := mem_pins.mp hi
  exact in_region ht (t.test_supp hi)

theorem color_region (hi : i ∈ region D) : color i = .E := by
  obtain ⟨t,_,hi⟩ := Finset.mem_biUnion.mp hi
  exact t.colors _ hi

theorem color_leg (hi : i ∈ legs D) : color i = .E := color_region (legs_region hi)

/-- Disjoint axis budgets. -/
def Separate (S D : Finset Draw) : Prop := Disjoint (region S) (region D)

theorem separate_singleton : Separate {t} D ↔ ∀ u ∈ D, Disjoint t.supp u.supp := by
  rw [Separate, region_singleton]
  simp [region, Finset.disjoint_left]
  grind

theorem Separate.disjoint (h : Separate S D) : Disjoint S D :=
  Finset.disjoint_left.mpr fun t hs hd =>
    Finset.disjoint_left.mp h (in_region hs t.y_supp) (in_region hd t.y_supp)

theorem Separate.eyes (h : Separate S D) : Disjoint (eyes S) (eyes D) :=
  Disjoint.mono eyes_region eyes_region h
theorem Separate.legs (h : Separate S D) : Disjoint (legs S) (legs D) :=
  Disjoint.mono legs_region legs_region h
theorem Separate.pins (h : Separate S D) : Disjoint (pins S) (pins D) :=
  Disjoint.mono pins_region pins_region h
theorem Separate.edges (h : Separate S D) : Disjoint (edges S) (edges D) :=
  disjoint_of_footprint h.pins

@[simp] theorem scan_empty : scan ∅ = 0 := by simp [scan]
@[simp] theorem scan_singleton : scan {t} = t.w.c • HMat.diagId {t.z} := by simp [scan]
theorem scan_union (h : Separate S D) : scan (S ∪ D) = scan S + scan D :=
  Finset.sum_union h.disjoint
theorem pinBase_union (h : Separate S D) : pinBase (S ∪ D) = pinBase S + pinBase D := by
  rw [pinBase, pins_union, HMat.diagId_union h.pins]

theorem scan_dp (D : Finset Draw) : (scan D).DP (legs D) := by
  induction D using Finset.induction with
  | empty => rw [scan_empty, legs_empty]; exact .zero
  | @insert t D ht ih =>
    rw [scan, Finset.sum_insert ht, ← Finset.singleton_union, legs_union, legs_singleton]
    exact (HMat.DP.rat_smul (.diagId _) t.w.c_pos).add_union ih

theorem pinBase_dp (D : Finset Draw) : (pinBase D).DP (pins D) := .diagId _

theorem Compatible.union (hs : Compatible S) (hd : Compatible D) (h : Separate S D) :
    Compatible (S ∪ D) := by
  rw [Compatible, Finset.coe_union, Set.pairwiseDisjoint_union]
  exact ⟨hs, hd, fun _ hi _ hj _ => Disjoint.mono (in_region hi) (in_region hj) h⟩

namespace Compatible

theorem separate (h : Compatible (S ∪ D)) (hs : Disjoint S D) : Separate S D := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨t,ht,hi⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨u,hu,hj⟩ := Finset.mem_biUnion.mp hj
  exact Finset.disjoint_left.mp (h (Finset.mem_union_left D ht) (Finset.mem_union_right S hu)
    (ne_of_mem_of_not_mem ht (Finset.disjoint_right.mp hs hu))) hi hj

theorem erase (h : Compatible D) (t : Draw) : Compatible (D.erase t) :=
  h.subset (Finset.erase_subset ..)

theorem sep_erase (h : Compatible D) (ht : t ∈ D) : Separate {t} (D.erase t) :=
  separate (by simpa [ht]) (by simp)

/-- Induct on a compatible batch by adjoining a single trial on the left. -/
@[elab_as_elim] theorem build {motive : Finset Draw → Prop}
    (empty : motive ∅)
    (add : ∀ t D, Compatible D → Separate {t} D → motive D → motive ({t} ∪ D))
    (D) (h : Compatible D) : motive D := by
  induction D using Finset.induction with
  | empty => exact empty
  | @insert t D ht ih =>
    rw [← Finset.singleton_union] at h ⊢
    have hd := h.subset Finset.subset_union_right
    exact add _ _ hd (h.separate (by simpa)) (ih hd)

variable (h : Compatible D)
include h

theorem batch : Batch (edges D) := by
  refine build ?_ ?_ D h
  · simp
  · intro t D _ s ih
    rw [edges_union]
    exact Batch.union (by simpa using t.batch) ih s.pins

theorem card_edges : (edges D).card = D.card * 4 := by
  refine build ?_ ?_ D h
  · simp
  · intro t D _ s ih
    rw [edges_union, Finset.card_union_of_disjoint s.edges, ih,
      Finset.card_union_of_disjoint s.disjoint, Finset.card_singleton, edges_singleton,
      Draw.tests, Finset.card_image_of_injective _ t.fresh.inj]
    simp [add_mul]

theorem eq_touch (ht : t ∈ D) (hu : u ∈ D) (hi : i ∈ t.supp) (hj : i ∈ u.supp) : t = u :=
  by_contradiction fun ne => Finset.disjoint_left.mp (h ht hu ne) hi hj

theorem y_inj : Set.InjOn Draw.y ↑D :=
  fun t ht u hu e => h.eq_touch ht hu t.y_supp (e.symm ▸ u.y_supp)
theorem z_inj : Set.InjOn Draw.z ↑D :=
  fun t ht u hu e => h.eq_touch ht hu t.z_supp (e.symm ▸ u.z_supp)

theorem eyes_legs : Disjoint (eyes D) (legs D) := by
  refine Finset.disjoint_left.mpr fun _ hi hj => ?_
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨u,hu,e⟩ := Finset.mem_image.mp hj
  obtain rfl := h.eq_touch ht hu t.y_supp (e ▸ u.z_supp)
  exact t.y_ne_z e.symm

theorem eyes_pins : Disjoint (eyes D) (pins D) := by
  refine Finset.disjoint_left.mpr fun _ hi hj => ?_
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨u,hu,e⟩ := mem_pins.mp hj
  obtain rfl := h.eq_touch ht hu t.y_supp (u.test_supp e)
  exact t.y_avoid (t.footprint_extra e)

theorem legs_pins : Disjoint (legs D) (pins D) := by
  refine Finset.disjoint_left.mpr fun _ hi hj => ?_
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨u,hu,e⟩ := mem_pins.mp hj
  obtain rfl := h.eq_touch ht hu t.z_supp (u.test_supp e)
  exact t.z_avoid e

theorem scan_at (ht : t ∈ D) : (scan D).diagonal t.z = t.w.c := by
  have s := h.sep_erase ht
  have hz : t.z ∈ legs {t} := by simp
  rw [← Finset.insert_erase ht, ← Finset.singleton_union, scan_union s,
    HMat.diagonal_add, (scan_dp _).on.diagonal_eq_zero (Finset.disjoint_left.mp s.legs hz)]
  simp [HMat.diagonal_rat_smul, HMat.diagonal_diagId]

end Compatible

variable {s : Finset ℕ} {A : HMat ℕ}

theorem vfield : s ⊆ fieldAxes s D := Finset.subset_union_left
theorem hfield : legs D ⊆ fieldAxes s D := Finset.subset_union_right
theorem field_all : fieldAxes s D ⊆ allAxes s D := Finset.subset_union_left
theorem pins_all : pins D ⊆ allAxes s D := Finset.subset_union_right

namespace Plays
variable (p : Plays D s A)
include p

theorem eyes_sub : eyes D ⊆ s := by
  intro i hi
  obtain ⟨_,ht,rfl⟩ := Finset.mem_image.mp hi
  exact (p.each ht).y

theorem apart : Disjoint s (legs D) := by
  refine Finset.disjoint_right.mpr fun _ hi => ?_
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.disjoint_right.mp (p.each ht).extra t.z_extra

theorem apart_pins : Disjoint s (pins D) := by
  refine Finset.disjoint_right.mpr fun _ hi => ?_
  obtain ⟨t,ht,hi⟩ := mem_pins.mp hi
  exact Finset.disjoint_right.mp (p.each ht).extra (t.footprint_extra hi)

theorem fresh : Fresh (fieldAxes s D) (edges D) where
  batch := p.compatible.batch
  disjoint := Finset.disjoint_union_left.mpr ⟨p.apart_pins, p.compatible.legs_pins⟩

theorem field_dp : (fieldBase A D).DP (fieldAxes s D) :=
  p.dp.add_union (scan_dp D)

theorem base_dp : (batchBase A D).DP (allAxes s D) :=
  p.field_dp.add_union (pinBase_dp D)

theorem field_at (hi : i ∈ s) : (fieldBase A D).diagonal i = A.diagonal i := by
  rw [fieldBase, HMat.diagonal_add,
    (scan_dp D).on.diagonal_eq_zero (Finset.disjoint_left.mp p.apart hi), add_zero]

theorem field_y (ht : t ∈ D) : (fieldBase A D).diagonal t.y = t.w.a :=
  (p.field_at (p.each ht).y).trans (p.each ht).coord

theorem field_z (ht : t ∈ D) : (fieldBase A D).diagonal t.z = t.w.c := by
  rw [fieldBase, HMat.diagonal_add,
    p.dp.on.diagonal_eq_zero (Finset.disjoint_right.mp p.apart (in_legs ht)),
    zero_add, p.compatible.scan_at ht]

theorem base_field (hi : i ∈ fieldAxes s D) :
    (batchBase A D).diagonal i = (fieldBase A D).diagonal i := by
  rw [batchBase, HMat.diagonal_add,
    (pinBase_dp D).on.diagonal_eq_zero (Finset.disjoint_left.mp p.fresh.disjoint hi), add_zero]

theorem base_pin (hi : i ∈ pins D) : (batchBase A D).diagonal i = 1 := by
  rw [batchBase, HMat.diagonal_add,
    p.field_dp.on.diagonal_eq_zero (Finset.disjoint_right.mp p.fresh.disjoint hi),
    zero_add, pinBase, HMat.diagonal_diagId, ite_eq_left hi]

end Plays

end OAI.NumberTheory.BSD.RADCOM.Trials
