module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameZip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWrap

/-!
# Frames on subquotients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Ivl.Within

open Cut
variable {S : PP Mat} {I J I' J' : Ivl S}

theorem wrap_ident (i : I'.Within I) : I.ident.wrap I' I' = I'.ident := by
  rw [wrap_eq, i.ident_seq, I'.rel_ident.seq_ident]

theorem wrap_zero (i : I'.Within I) (j : J'.Within J) :
    (I.zero J).wrap I' J' = I'.zero J' := by
  rw [wrap, Ivl.zero, Ivl.zero, clamp, prod_hi, prod_lo,
    prod_inf_prod, prod_sup_prod, inf_of_le_right i.hi_le,
    sup_of_le_left I'.le, sup_of_le_right (inf_le_left.trans j.lo_le)]

theorem rel (i : I'.Within I) (j : J'.Within J) {R : Cut S} (h : R.Rel I' J') :
    R.Rel I J :=
  (i.prod j).has h

end Ivl.Within

namespace FrameSum

open Pt Cut
open Finset hiding Nonempty
variable {S : PP Mat}
variable {κ : Type} {F F' F'' : FrameSum S κ}
    {I I' I'' : Ivl S} {J J' J'' : κ → Ivl S}
    {X Y R T : κ → Cut S} {A B : Cut S}
    {x y : Pt S} {u v : κ → Pt S}

/-- Zip subquotients. -/
@[simps]
def zipIvl [Fintype κ] (F : FrameSum S κ) (K : κ → Ivl S) : Ivl S where
  lo := F.zip fun i => (K i).lo
  hi := F.zip fun i => (K i).hi
  le := F.zip_mono fun i => (K i).le

/-- Restrict to a frame for the zipped subquotient. -/
@[simps]
def wrap [Fintype κ] (F : FrameSum S κ) (K : κ → Ivl S) : FrameSum S κ where
  inc i := (F.inc i).wrap (K i) (F.zipIvl K)
  proj i := (F.proj i).wrap (F.zipIvl K) (K i)

namespace Good

variable [Fintype κ] [Nonempty κ]
variable (h : F.Good I J) (h' : F'.Good I' J') (h'' : F''.Good I'' J'')
include h

theorem zipIvl_self : F.zipIvl J = I := Ivl.ext h.zip_lo h.zip_hi

theorem within_zipIvl (K) : (F.zipIvl K).Within I :=
  ⟨(h.has_zip _).1, (h.has_zip _).2⟩

end Good

variable [Fintype κ] {K K' : κ → Ivl S}

theorem zipIvl_has (F : FrameSum S κ) (hx : ∀ i, (K i).Has (X i)) :
    (F.zipIvl K).Has (F.zip X) :=
  ⟨F.zip_mono fun i => (hx i).1, F.zip_mono fun i => (hx i).2⟩

theorem zipIvl_rel (F F' : FrameSum S κ) (hr : ∀ i, (R i).Rel (K i) (K' i)) :
    (F.zipRel F' R).Rel (F.zipIvl K) (F'.zipIvl K') := by
  constructor
  · rw [Ivl.prod_lo, zipIvl_lo, zipIvl_lo, prod_zip]
    exact F.zipRel_mono F' fun i => (hr i).1
  · rw [Ivl.prod_hi, zipIvl_hi, zipIvl_hi, prod_zip]
    exact F.zipRel_mono F' fun i => (hr i).2

namespace Good

variable [Nonempty κ]
variable (h : F.Good I J) (k : ∀ i, (K i).Within (J i))
include h k

omit [Nonempty κ] in
theorem fits_inc (i) : (F.inc i).Fits (K i) (F.zipIvl K) where
  hi_le_dom := (k i).hi_le.trans (h.inc_hom i).dom.ge
  image_hi_le := F.le_zip (fun i => (K i).hi) i
  image_lo_le := F.le_zip (fun i => (K i).lo) i

theorem fits_proj (i) : (F.proj i).Fits (F.zipIvl K) (K i) where
  hi_le_dom := (h.within_zipIvl _).hi_le.trans (h.proj_hom i).dom.ge
  image_hi_le := (h.image_proj_zip (fun j => (k j).has_hi) i).le
  image_lo_le := (h.image_proj_zip (fun j => (k j).has_lo) i).le

theorem wrap : (F.wrap K).Good (F.zipIvl K) K where
  inc_hom i := (h.fits_inc k i).hom_wrap
  proj_hom i := (h.fits_proj k i).hom_wrap
  inc_proj i := by
    rw [wrap_inc, wrap_proj, ← (h.fits_inc k i).wrap_seq (h.fits_proj k i),
      h.inc_proj, (k i).wrap_ident]
  inc_proj_ne {i j} e := by
    rw [wrap_inc, wrap_proj, ← (h.fits_inc k i).wrap_seq (h.fits_proj k j),
      h.inc_proj_ne e, (k i).wrap_zero (k j)]
  full := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (h.fits_inc k i).hom_wrap.rel.ran_le
    · refine Finset.sup_mono_fun fun i _ => ?_
      rw [wrap_inc, (h.fits_inc k i).ran_wrap]
      exact le_sup_left

theorem coord_wrap (hx : x ∈ (F.zipIvl K).hi) (a : F.Coord x u) :
    (F.wrap K).Coord x u :=
  fun i => (h.fits_proj k i).mem_wrap hx (a i)

theorem zip_wrap (hx : ∀ i, (K i).Has (X i)) :
    (F.wrap K).zip X = F.zip X := by
  refine (h.wrap k).ext_sub ((h.wrap k).has_zip _) (F.zipIvl_has hx) fun x _ m => ?_
  have d := (h.wrap k).hi_of_coord m
  obtain ⟨u, a⟩ := h.exists_coord ((h.within_zipIvl _).hi_le d)
  rw [(h.wrap k).mem_zip hx (h.coord_wrap k d a),
    h.mem_zip (fun i => (k i).has (hx i)) a]

theorem zipRel_wrap (h' : F'.Good I' J') (k' : ∀ i, (K' i).Within (J' i))
    (hr : ∀ i, (R i).Rel (K i) (K' i)) :
    (F.wrap K).zipRel (F'.wrap K') R = F.zipRel F' R := by
  refine (h.wrap k).ext_rel (h'.wrap k') ((h.wrap k).rel_zipRel (h'.wrap k') _)
    (F.zipIvl_rel F' hr) fun x _ y _ m n => ?_
  have d := (h.wrap k).hi_of_coord m
  have e := (h'.wrap k').hi_of_coord n
  obtain ⟨u, a⟩ := h.exists_coord ((h.within_zipIvl _).hi_le d)
  obtain ⟨v, b⟩ := h'.exists_coord ((h'.within_zipIvl _).hi_le e)
  rw [(h.wrap k).mem_zipRel (h'.wrap k') hr (h.coord_wrap k d a) (h'.coord_wrap k' e b),
    h.mem_zipRel h' (fun i => (k i).rel (k' i) (hr i)) a b]

theorem ident_zipIvl :
    (F.zipIvl K).ident = F.zipRel F (fun i => (K i).ident) :=
  (h.wrap k).zipRel_ident.symm.trans (h.zipRel_wrap k h k fun i => (K i).rel_ident)

theorem clamp_zip (hx : ∀ i, (J i).Has (X i)) :
    (F.zipIvl K).clamp (F.zip X) = F.zip (fun i => (K i).clamp (X i)) := by
  simp only [← Ivl.image_ident, h.ident_zipIvl k]
  exact h.image_zipRel h (fun i => (k i).rel (k i) (K i).rel_ident) hx

theorem wrap_zipRel (h' : F'.Good I' J') (k' : ∀ i, (K' i).Within (J' i))
    (hr : ∀ i, (R i).Rel (J i) (J' i)) :
    (F.zipRel F' R).wrap (F.zipIvl K) (F'.zipIvl K') =
      F.zipRel F' (fun i => (R i).wrap (K i) (K' i)) := by
  have r (i) := (k i).rel (k i) (K i).rel_ident
  have r' (i) := (k' i).rel (k' i) (K' i).rel_ident
  simp only [wrap_eq, h.ident_zipIvl k, h'.ident_zipIvl k']
  rw [h.seq_zipRel h' h' hr r']
  exact h.seq_zipRel h h' r fun i => (hr i).seq (r' i)

omit k in
theorem sub_zip (hx : ∀ i, (J i).Has (X i)) :
    I.sub (F.zip X) = F.zipIvl (fun i => (J i).sub (X i)) := by
  rw [← h.zipIvl_self]
  exact Ivl.ext rfl (h.clamp_zip (fun i => ⟨le_rfl, le_rfl⟩) hx)

omit k in
theorem quot_zip (hx : ∀ i, (J i).Has (X i)) :
    I.quot (F.zip X) = F.zipIvl (fun i => (J i).quot (X i)) := by
  rw [← h.zipIvl_self]
  exact Ivl.ext (h.clamp_zip (fun i => ⟨le_rfl, le_rfl⟩) hx) rfl

end Good
end FrameSum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
