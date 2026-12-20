module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-! Charge and length formulas for slices. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
open OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}

namespace Valid
variable (h : s.Valid) (q : C.Charge)
include h

theorem charge_pull (hu : U ≤ s.obj.full) : q (s.pull U) = q U + q s.lo := by
  rw [pull, lo_eq, q.map_mono_arr h.mono, q.map_mono_arr h.mono, q.comap, h.epi.im,
      h.p.tgt, inf_eq_right.mpr hu]
  · rw [← h.p_src]; exact s.p.ker_le_full
  · rw [← h.p_src]; exact s.p.comap_le_full _

theorem charge_obj : q.obj s.obj = q s.hi - q s.lo := by
  rw [← h.pull_full,h.charge_pull q le_rfl,add_sub_cancel_right,q.full]

theorem charge_mid : q.obj s.mid = q s.hi := by
  rw [hi,q.im,q.arr_mono h.mono,h.i.src]

theorem charge_gap_pull (hu : U ≤ s.obj.full) (V : C.Cut) :
    q.gap (s.pull U) (s.pull V) = q.gap U V := by
  rw [Charge.gap,Charge.gap,← h.pull_inf,h.charge_pull q hu,
    h.charge_pull q (inf_le_left.trans hu), add_sub_add_right_eq_sub]

theorem charge_push (hu : U ≤ s.hi) : q (s.push U) = q.gap U s.lo := by
  rw [q.gap_eq_sup, ← inf_eq_left.mpr hu, ← h.pull_push',
    h.charge_pull q (h.push_le _), add_sub_cancel_right, inf_eq_left.mpr hu]

theorem charge_gap_push (hu : U ≤ s.hi) (V : C.Cut) :
    q.gap (s.push U) V = q.gap U (s.pull V) := by
  rw [← h.charge_gap_pull q (h.push_le _), h.pull_push', inf_eq_left.mpr hu,
    q.gap_eq_sup,q.gap_eq_sup,sup_assoc,sup_eq_right.mpr (s.lo_le_pull _)]

variable [C.Length]

theorem rk_obj : s.obj.rk = len s.hi - len s.lo :=
  h.charge_obj (Length.charge C)

theorem rk_mid : s.mid.rk = len s.hi := h.charge_mid (Length.charge C)

theorem rk_mid_le : s.mid.rk ≤ s.host.rk := h.rk_mid ▸ len_mono h.hi_le

theorem rk_obj_le : s.obj.rk ≤ s.host.rk := by
  rw [h.rk_obj]
  exact (sub_le_self _ s.lo.len_nonneg).trans (len_mono h.hi_le)

theorem len_pull (hu : U ≤ s.obj.full) : len (s.pull U) = len U + len s.lo :=
  h.charge_pull (Length.charge C) hu

theorem gap_pull (hu : U ≤ s.obj.full) (V : C.Cut) :
    gap (s.pull U) (s.pull V) = gap U V :=
  h.charge_gap_pull (Length.charge C) hu V

theorem dist_pull (hu : U ≤ s.obj.full) (hv : V ≤ s.obj.full) :
    dist (s.pull U) (s.pull V) = dist U V := by
  rw [Cut.dist_eq, Cut.dist_eq, d1,d1,h.gap_pull hu,h.gap_pull hv]

theorem len_push (hu : U ≤ s.hi) : len (s.push U) = gap U s.lo :=
  h.charge_push (Length.charge C) hu

theorem gap_push (hu : U ≤ s.hi) (V : C.Cut) :
    gap (s.push U) V = gap U (s.pull V) :=
  h.charge_gap_push (Length.charge C) hu V

end Valid
variable [C.Length]


theorem gap_pull_le (s : C.Slice) (U V : C.Cut) :
    gap (s.pull U) (s.pull V) ≤ gap U V :=
  (s.i.gap_map_le _ _).trans (s.p.gap_comap_le U V)

theorem dist_pull_le (s : C.Slice) (U V : C.Cut) :
    dist (s.pull U) (s.pull V) ≤ dist U V :=
  (s.i.dist_map_le _ _).trans (s.p.dist_comap_le U V)

theorem lipschitz_pull (s : C.Slice) : LipschitzWith 1 s.pull :=
  .of_dist_le_mul fun x y => by simpa using s.dist_pull_le x y

theorem continuous_pull (s : C.Slice) : Continuous s.pull := s.lipschitz_pull.continuous

theorem gap_push_le (s : C.Slice) (U V : C.Cut) :
    gap (s.push U) (s.push V) ≤ gap U V :=
  (s.p.gap_map_le _ _).trans (s.i.gap_comap_le U V)

theorem dist_push_le (s : C.Slice) (U V : C.Cut) :
    dist (s.push U) (s.push V) ≤ dist U V :=
  (s.p.dist_map_le _ _).trans (s.i.dist_comap_le U V)

theorem lipschitz_push (s : C.Slice) : LipschitzWith 1 s.push :=
  .of_dist_le_mul fun x y => by simpa using s.dist_push_le x y

theorem continuous_push (s : C.Slice) : Continuous s.push := s.lipschitz_push.continuous


theorem Over.len_eq (h : Over s t f g) : len g = gap (f.map s.hi) t.lo := by
  rw [← Arr.len_im,h.im,h.tgt.len_push h.span.hi]

theorem Over.len_id (h : Over s t X.id g) : len g = gap s.hi t.lo := by
  rw [h.len_eq,h.host_src,Ob.map_id,inf_eq_left.mpr h.src.hi_le]

theorem Over.src_sub_len (h : Over s t X.id g) :
    s.obj.rk - len g ≤ gap t.lo s.lo := by
  rw [h.src.rk_obj, ← gap_of_ge s.lo_le_hi,h.len_id]
  exact sub_le_iff_le_add'.mpr (gap_triangle ..)

theorem Over.tgt_sub_len (h : Over s t X.id g) :
    t.obj.rk - len g ≤ gap t.hi s.hi := by
  rw [h.tgt.rk_obj, ← gap_of_ge t.lo_le_hi,h.len_id]
  exact sub_le_iff_le_add.mpr (gap_triangle ..)

theorem Valid.rk_sub (hs : s.Valid) (ht : t.Valid) :
    s.obj.rk - t.obj.rk ≤ gap s.hi t.hi + gap t.lo s.lo := by
  rw [hs.rk_obj,ht.rk_obj,sub_sub_sub_comm]
  rw [sub_eq_add_neg,neg_sub]
  exact add_le_add (sub_le_gap _ _) (sub_le_gap _ _)

theorem Valid.dist_rk (hs : s.Valid) (ht : t.Valid) :
    dist s.obj.rk t.obj.rk ≤ dist s.hi t.hi + dist s.lo t.lo := by
  rw [hs.rk_obj,ht.rk_obj]
  rw [Real.dist_eq, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (abs_sub_le_d1 ..) (abs_sub_le_d1 ..))

end OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
