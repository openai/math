module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub

/-! A valid slice identifies a lattice interval. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}

namespace Slice

theorem pull_mono (s : C.Slice) (h : U ≤ V) : s.pull U ≤ s.pull V :=
  s.i.map_mono (s.p.comap_mono h)

theorem push_mono (s : C.Slice) (h : U ≤ V) : s.push U ≤ s.push V :=
  s.p.map_mono (s.i.comap_mono h)

@[simp] theorem pull_bot (s : C.Slice) : s.pull ⊥ = s.lo := rfl

theorem lo_le_pull (s : C.Slice) (U : C.Cut) : s.lo ≤ s.pull U := s.pull_mono bot_le

theorem pull_le_hi (s : C.Slice) (U : C.Cut) : s.pull U ≤ s.hi := s.i.map_le_im _

theorem lo_le_hi (s : C.Slice) : s.lo ≤ s.hi := s.pull_le_hi ⊥

theorem lo_eq (s : C.Slice) : s.lo = s.i.map s.p.ker := rfl

theorem hi_eq (s : C.Slice) : s.hi = s.i.im := rfl

theorem push_sup (s : C.Slice) (hV : V ≤ s.hi) (U : C.Cut) : s.push (U ⊔ V) = s.push U ⊔ s.push V := by
  rw [push, s.i.comap_sup hV, Arr.map_sup]; rfl

theorem Rel.hi (h : s.Rel x y) : x ∈ s.hi := by
  obtain ⟨_, _, rfl, _⟩ := h
  exact s.i.apply_mem_im _

theorem rel_zero (s : C.Slice) : s.Rel 0 0 :=
  ⟨0, Cut.zero_mem _, map_zero _, map_zero _⟩

theorem Rel.add {x' y' : C.El} (h : s.Rel x y) (h' : s.Rel x' y') :
    s.Rel (x + x') (y + y') := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  obtain ⟨z', hz', rfl, rfl⟩ := h'
  exact ⟨(z + z'), Cut.add_mem _ hz hz', map_add _ _ _, map_add _ _ _⟩

theorem Rel.neg (h : s.Rel x y) :
    s.Rel (-x) (-y) := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  exact ⟨(-z), Cut.neg_mem _ hz, map_neg _ _, map_neg _ _⟩

theorem Rel.sub {x' y' : C.El} (h : s.Rel x y) (h' : s.Rel x' y') :
    s.Rel (x - x') (y - y') := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  obtain ⟨z', hz', rfl, rfl⟩ := h'
  exact ⟨(z - z'), Cut.sub_mem _ hz hz', map_sub _ _ _, map_sub _ _ _⟩


theorem rel_of_mem (hz : x ∈ s.mid.full) : s.Rel (s.i x) (s.p x) :=
  ⟨x, hz, rfl, rfl⟩

namespace Valid

variable (h : s.Valid)
include h

theorem hi_le : s.hi ≤ s.host.full := by
  rw [← h.i.tgt]
  exact s.i.im_le_full

theorem lo_le : s.lo ≤ s.host.full := s.lo_le_hi.trans h.hi_le

theorem pull_le (U : C.Cut) : s.pull U ≤ s.host.full := (s.pull_le_hi _).trans h.hi_le

theorem push_le (U : C.Cut) : s.push U ≤ s.obj.full := by
  rw [← h.p.tgt]
  exact s.p.map_le_full _

theorem p_src : s.p.src = s.i.src := h.p.src.trans h.i.src.symm

theorem pull_full : s.pull s.obj.full = s.hi := by
  rw [pull, Arr.comap_full h.p.tgt, h.p_src]; rfl

theorem pull_inf_full (U : C.Cut) : s.pull (U ⊓ s.obj.full) = s.pull U := by
  rw [pull, ← h.p.tgt, Arr.comap_inf_tgt]; rfl

theorem pull_inf (U V : C.Cut) : s.pull (U ⊓ V) = s.pull U ⊓ s.pull V := by
  rw [pull, Arr.comap_inf, h.mono.map_inf]; rfl

theorem pull_sup (U V : C.Cut) : s.pull (U ⊔ V) = s.pull U ⊔ s.pull V := by
  rw [pull, h.epi.comap_sup, Arr.map_sup]; rfl

theorem push_inf_hi (U : C.Cut) : s.push (U ⊓ s.hi) = s.push U := by
  rw [push, Arr.comap_inf, hi, Arr.comap_im, ← h.p_src, Arr.map_inf_src]; rfl

theorem comap_pull (U : C.Cut) : s.i.comap (s.pull U) = s.p.comap U := by
  apply h.mono.comap_map
  rw [← h.p_src]; exact s.p.comap_le_full _

theorem comap_lo : s.i.comap s.lo = s.p.ker := h.comap_pull ⊥

theorem push_inf (hV : s.lo ≤ V) (U : C.Cut) : s.push (U ⊓ V) = s.push U ⊓ s.push V := by
  have hl : s.p.ker ≤ s.i.comap V := h.comap_lo ▸ s.i.comap_mono hV
  rw [push, Arr.comap_inf, Arr.map_inf hl]; rfl

theorem pull_push' (U : C.Cut) : s.pull (s.push U) = U ⊓ s.hi ⊔ s.lo := by
  rw [pull, push, Arr.comap_map, Arr.map_sup, h.p_src, Arr.map_inf_src, Arr.map_comap,
    inf_comm, sup_comm]; rfl

theorem pull_push (hl : s.lo ≤ U) (hu : U ≤ s.hi) : s.pull (s.push U) = U := by
  rw [h.pull_push', inf_eq_left.mpr hu, sup_eq_left.mpr hl]

theorem push_pull' (U : C.Cut) : s.push (s.pull U) = U ⊓ s.obj.full := by
  rw [push, h.comap_pull, Arr.map_comap, h.epi.im, h.p.tgt, inf_comm]

theorem push_pull (hu : U ≤ s.obj.full) : s.push (s.pull U) = U := by
  rw [h.push_pull', inf_eq_left.mpr hu]

theorem pull_le_pull_iff (hu : U ≤ s.obj.full) : s.pull U ≤ s.pull V ↔ U ≤ V := by
  refine ⟨fun hle => ?_, s.pull_mono⟩
  have H := s.push_mono hle
  rwa [h.push_pull hu, h.push_pull', le_inf_iff, and_iff_left hu] at H

theorem pull_inj (hu : U ≤ s.obj.full) (hv : V ≤ s.obj.full) :
    s.pull U = s.pull V ↔ U = V := by
  rw [le_antisymm_iff, h.pull_le_pull_iff hu, h.pull_le_pull_iff hv, ← le_antisymm_iff]

theorem push_lo : s.push s.lo = ⊥ := h.push_pull bot_le

theorem push_bot : s.push ⊥ = ⊥ :=
  bot_unique ((s.push_mono bot_le).trans h.push_lo.le)

theorem push_hi : s.push s.hi = s.obj.full := h.pull_full ▸ h.push_pull le_rfl

theorem push_full : s.push s.host.full = s.obj.full := by
  rw [← h.push_inf_hi, inf_eq_right.mpr h.hi_le, h.push_hi]

theorem push_sup_lo (U : C.Cut) : s.push (U ⊔ s.lo) = s.push U := by
  rw [s.push_sup s.lo_le_hi, h.push_lo, sup_bot_eq]

theorem push_le_iff (hu : U ≤ s.hi) : s.push U ≤ V ↔ U ≤ s.pull V := by
  rw [← h.pull_le_pull_iff (h.push_le _), h.pull_push', inf_eq_left.mpr hu, sup_le_iff,
      and_iff_left (s.lo_le_pull V)]

theorem push_eq_bot_iff (hu : U ≤ s.hi) : s.push U = ⊥ ↔ U ≤ s.lo := by
  rw [← le_bot_iff, h.push_le_iff hu, pull_bot]

theorem push_le_push_iff (hu : U ≤ s.hi) (hl : s.lo ≤ V) :
    s.push U ≤ s.push V ↔ U ≤ V := by
  rw [h.push_le_iff hu, h.pull_push',
      sup_eq_left.mpr (le_inf hl s.lo_le_hi), le_inf_iff, and_iff_left hu]

theorem push_inj (lu : s.lo ≤ U) (hu : U ≤ s.hi) (lv : s.lo ≤ V) (hv : V ≤ s.hi) :
    s.push U = s.push V ↔ U = V := by
  rw [le_antisymm_iff, h.push_le_push_iff hu lv, h.push_le_push_iff hv lu, ← le_antisymm_iff]

theorem rel (z : C.El) : s.Rel (s.i z) (s.p z) :=
  ⟨s.mid.id z, Ob.id_mem _ _, Arr.apply_id h.i.src z, Arr.apply_id h.p.src z⟩

theorem host_mem (r : s.Rel x y) : x ∈ s.host.full := h.hi_le r.hi

theorem obj_mem (r : s.Rel x y) : y ∈ s.obj.full := by
  obtain ⟨_, _, _, rfl⟩ := r
  exact h.p.apply_mem _

theorem mem_hi : x ∈ s.hi ↔ ∃ y, s.Rel x y := by
  constructor
  · rintro ⟨z, _, rfl⟩
    exact ⟨_, h.rel z⟩
  · rintro ⟨_, r⟩
    exact r.hi

theorem exists_rel (hy : y ∈ s.obj.full) : ∃ x, s.Rel x y := by
  obtain ⟨z, _, rfl⟩ := h.epi.surj (by rw [h.p.tgt]; exact hy)
  exact ⟨_, h.rel z⟩

theorem unique {z : C.El} (r : s.Rel x y) (r' : s.Rel x z) : y = z := by
  unfold Rel at *
  rw [← h.i.src] at r r'
  obtain ⟨_, ha, rfl, rfl⟩ := r
  obtain ⟨_, hb, e, rfl⟩ := r'
  rw [h.mono.inj hb ha e]

theorem mem_pull : x ∈ s.pull U ↔ ∃ y ∈ U, s.Rel x y := by
  constructor
  · rintro ⟨z, ⟨_, hU⟩, rfl⟩
    exact ⟨_, hU, h.rel _⟩
  · rintro ⟨_, hy, z, hz, rfl, rfl⟩
    exact ⟨z, ⟨by rw [h.p.src]; exact hz, hy⟩, rfl⟩

theorem mem_push : y ∈ s.push U ↔ ∃ x ∈ U, s.Rel x y := by
  constructor
  · rintro ⟨z, ⟨_, hU⟩, rfl⟩
    exact ⟨_, hU, h.rel _⟩
  · rintro ⟨_, hx, z, hz, rfl, rfl⟩
    exact ⟨z, ⟨by rw [h.i.src]; exact hz, hx⟩, rfl⟩

theorem mem_lo : x ∈ s.lo ↔ s.Rel x 0 := by
  simp only [lo, h.mem_pull, Cut.mem_bot, exists_eq_left]

theorem mem_pull_iff (r : s.Rel x y) : x ∈ s.pull U ↔ y ∈ U := by
  rw [h.mem_pull]
  refine ⟨?_, fun hy => ⟨_, hy, r⟩⟩
  rintro ⟨z, hz, r'⟩
  rwa [h.unique r r']

theorem mem_push_iff (r : s.Rel x y) (hlo : s.lo ≤ U) : y ∈ s.push U ↔ x ∈ U := by
  rw [← h.mem_pull_iff r, h.pull_push', sup_eq_left.mpr (le_inf hlo s.lo_le_hi),
    Cut.mem_inf, and_iff_left r.hi]

theorem mem_lo_iff (r : s.Rel x y) : x ∈ s.lo ↔ y = 0 := h.mem_pull_iff r

theorem sub_mem_lo_iff {x' y' : C.El} (r : s.Rel x y) (r' : s.Rel x' y') :
    x - x' ∈ s.lo ↔ y = y' := by
  rw [h.mem_lo_iff (r.sub r'), sub_eq_zero]

end Valid
end Slice

namespace Ob
open Slice

@[simp] theorem host_whole (X : C.Ob) :
    (X.whole).host = X := rfl

@[simp] theorem mid_whole (X : C.Ob) :
    (X.whole).mid = X := rfl

@[simp] theorem obj_whole (X : C.Ob) :
    (X.whole).obj = X := rfl

@[simp] theorem i_whole (X : C.Ob) :
    (X.whole).i = X.id := rfl

@[simp] theorem p_whole (X : C.Ob) :
    (X.whole).p = X.id := rfl


@[simp] theorem valid_whole (X : C.Ob) : X.whole.Valid :=
  ⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, X.mono_id, X.epi_id⟩

theorem rel_whole_iff : X.whole.Rel x y ↔ x = y ∧ x ∈ X.full := by
  constructor
  · rintro ⟨_, _, rfl, rfl⟩
    exact ⟨rfl, id_mem _ _⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, id_apply hx, id_apply hx⟩

theorem pull_whole (X : C.Ob) (U : C.Cut) : X.whole.pull U = U ⊓ X.full := by
  rw [pull, i_whole, p_whole, Arr.map_comap, im_id, inf_comm]

theorem push_whole (X : C.Ob) (U : C.Cut) : X.whole.push U = U ⊓ X.full :=
  pull_whole X U

@[simp] theorem lo_whole (X : C.Ob) : X.whole.lo = ⊥ := by rw [lo, pull_whole, bot_inf_eq]

@[simp] theorem hi_whole (X : C.Ob) : X.whole.hi = X.full := im_id X

section
variable [C.Reg]

@[simp] theorem host_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).host = X := rfl

@[simp] theorem mid_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).mid = X.sub U := rfl

@[simp] theorem obj_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).obj = X.sub U := rfl

@[simp] theorem i_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).i = X.incl U := rfl

@[simp] theorem p_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).p = (X.sub U).id := rfl


@[simp] theorem valid_subSlice (X : C.Ob) (U : C.Cut) : (X.subSlice U).Valid :=
  ⟨incl_on X U, ⟨rfl,rfl⟩, mono_incl X U, epi_id (X.sub U)⟩

theorem pull_subSlice (X : C.Ob) (U V : C.Cut) :
    (X.subSlice U).pull V = (X.incl U).map V := by
  rw [pull, i_subSlice, p_subSlice, comap_id]
  exact Arr.map_inf_src _ _

theorem push_subSlice (X : C.Ob) (U V : C.Cut) :
    (X.subSlice U).push V = (X.incl U).comap V := by
  rw [push, i_subSlice, p_subSlice, map_id]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

@[simp] theorem lo_subSlice (X : C.Ob) (U : C.Cut) : (X.subSlice U).lo = ⊥ := by
  rw [lo, pull_subSlice, Arr.map_bot]

theorem hi_subSlice (h : U ≤ X.full) : (X.subSlice U).hi = U := im_incl h
end

section
variable [C.Coker]

@[simp] theorem host_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).host = X := rfl

@[simp] theorem mid_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).mid = X := rfl

@[simp] theorem obj_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).obj = X.quot U := rfl

@[simp] theorem i_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).i = X.id := rfl

@[simp] theorem p_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).p = X.proj U := rfl


@[simp] theorem valid_quotSlice (X : C.Ob) (U : C.Cut) : (X.quotSlice U).Valid :=
  ⟨⟨rfl,rfl⟩, proj_on X U, mono_id X, epi_proj X U⟩

theorem pull_quotSlice (X : C.Ob) (U V : C.Cut) :
    (X.quotSlice U).pull V = (X.proj U).comap V := by
  rw [pull, i_quotSlice, p_quotSlice, map_id, ← show (X.proj U).src.full = X.full by simp]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

theorem push_quotSlice (X : C.Ob) (U V : C.Cut) :
    (X.quotSlice U).push V = (X.proj U).map V := by
  rw [push, i_quotSlice, p_quotSlice, comap_id]
  simpa only [src_proj] using Arr.map_inf_src (X.proj U) V

theorem lo_quotSlice (h : U ≤ X.full) : (X.quotSlice U).lo = U := by
  rw [lo, pull_quotSlice, Arr.comap_bot, ker_proj h]

@[simp] theorem hi_quotSlice (X : C.Ob) (U : C.Cut) : (X.quotSlice U).hi = X.full := im_id X
end

section
variable [C.Ab]

@[simp] theorem host_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).host = X := rfl

@[simp] theorem mid_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).mid = X.sub V := rfl

@[simp] theorem obj_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).obj = X.cell U V := rfl

@[simp] theorem i_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).i = X.incl V := rfl

@[simp] theorem p_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).p = X.cls U V := rfl

@[simp] theorem valid_slice (X : C.Ob) (U V : C.Cut) : (X.slice U V).Valid :=
  ⟨incl_on X V, ⟨src_cls X U V, tgt_cls X U V⟩, mono_incl X V, epi_cls X U V⟩

theorem lo_slice (h : U ≤ V) (hv : V ≤ X.full) : (X.slice U V).lo = U :=
  map_ker_cls h hv

theorem hi_slice (hv : V ≤ X.full) : (X.slice U V).hi = V := im_incl hv
end

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
