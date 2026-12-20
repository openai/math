module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Strong
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Operations

/-!
# Phase mobility: proof
-/

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF
open Sheet Table Arr OAI.NumberTheory.HeckeWeil.AR

variable {W V : Coh} [W.Here] [V.Here] {P : GoodSet} {G : QGroup}
variable {F : PhaseRF W P G}


variable (hF : F.Valid)
include hF

attribute [local wt_fwd] Valid.rf

section Push
variable (f : W.Strong V) [f.Here]

private theorem loc_push {p d} (hp : p ∈ P) (hd : 0 ≤ d)
    (B w) {m} (hm : MeasurableSet m) :
    (F.push f).loc p d B w m = f.c.arr (F.loc p d B w m) :=
  ((hF.specializes hp hd B w hm).push (f.place _)).shadow

private theorem valid_push : (F.push f).Valid where
  rf := hF.rf.map f
  ρ_pos := by rw [push_fam, f.rho_table]; exact hF.ρ_pos
  proj_univ B w := by
    rw [push_proj, hF.proj_univ, f.g.arr_idT, push_fam, S_table, f.eta_ob]
  proj_compl B w {m} hm := by
    rwₒ [push_proj, hF.proj_compl B w hm, f.g.arr_subT, f.g.arr_idT,
      push_proj, push_fam, S_table, f.eta_ob]
  proj_inter B w {m n} hm hn := by
    rwₒ [push_proj, hF.proj_inter B w hm hn, f.g.arr_compT, push_proj, push_proj]
  len_proj B w {m} hm := by
    rwₒ [push_proj, ← len_im, ← f.g.cut_imT, f.len_cut (im_le_full _),
      len_im, hF.len_proj B w hm, push_intensity, push_fam, f.rho_table]
  proj_res B A w {m} hm := by
    rwₒ [push_proj, push_proj, push_fam, res_table, f.eta_arr, ← f.g.arr_compT,
      hF.proj_res B A w hm, f.g.arr_compT]
  proj_rad B p u v {m} hm := by
    rwₒ [push_proj, push_proj, push_fam, slot_table, rad_table, f.eta_arr,
      ← f.g.arr_compT, hF.proj_rad B p u v hm, f.g.arr_compT]
  specializable {p d} hp hd B w {m} hm :=
    ((hF.specializes hp hd B w hm).push (f.place _)).specializable

private theorem transport_push [EvalTheory] {R} (hr : F.Transport R) :
    (F.push f).Transport (R.push f) where
  loc_cross {p d} hp hd ω {B A} hc {n} hn w {m} hm := by
    rwₒ [push_fam, loc_push hF f hp hd A w hm,
      loc_push hF f hp hd B w (hm.preimage (by fun_prop)),
      hF.rf.cross_map f hp hd hc, ← f.c.arr_compT, ← f.c.arr_compT,
      ← f.c.arr_subT]
    rw [LocLen.arr, ← f.c.cut_imT, ← f.len_eval _ ω
      ((W.place p).local_red hd (F.fam.S A w))]
    exact hr.loc_cross hp hd (f.eval _ ω) hc hn w hm
    · wt

end Push

section Right
variable {Y : W.C.Ob}

private theorem loc_right {p d} (hp : p ∈ P) (hd : 0 ≤ d) (hy : W.Bundle Y)
    (B w) {m} (hm : MeasurableSet m) :
    (F.right Y).loc p d B w m = F.loc p d B w m * Y.id :=
  ((hF.specializes hp hd B w hm).mul_id (W.extended _) hy).shadow

private theorem valid_right (h : W.Neutral Y) (hy : 0 < W.r Y) : (F.right Y).Valid where
  rf := hF.rf.right h
  ρ_pos := by rw [right_fam, ρ_right]; exact mul_pos hF.ρ_pos hy
  proj_univ B w := by
    rw [right_proj, hF.proj_univ, right_fam, S_right, W.η.ob_mulT, Ob.id_mul]
  proj_compl B w {m} hm := by
    rwₒ [right_proj, hF.proj_compl B w hm, sub_mul_arr,
      right_proj, right_fam, S_right, W.η.ob_mulT, Ob.id_mul]
  proj_inter B w {m n} hm hn := by
    rwₒ [right_proj, hF.proj_inter B w hm hn, comp_mul_id, right_proj, right_proj]
  len_proj B w {m} hm := by
    rw [right_proj, len_mul, Ob.len_id, hF.len_proj B w hm,
      right_intensity, right_fam, ρ_right, mul_right_comm]
    rfl
  proj_res B A w {m} hm := by
    rwₒ [right_proj, right_proj, right_fam, res_right, W.η.arr_mulT, W.η.arr_idT,
      ← comp_mul_id, hF.proj_res B A w hm, comp_mul_id]
  proj_rad B p u v {m} hm := by
    rwₒ [right_proj, right_proj, right_fam, slot_right, rad_right,
      W.η.arr_mulT, W.η.arr_idT,
      ← comp_mul_id, hF.proj_rad B p u v hm, comp_mul_id]
  specializable {p d} hp hd B w {m} hm :=
    ((hF.specializes hp hd B w hm).mul_id (W.extended _) h.bundle).specializable

open Ob

omit hF [W.Here] in
private theorem eval_mul [EvalTheory] [W.Strict] {v : W.Place} (ω : v.Ev)
    (hy : W.Bundle Y) {X U} (hx : v.Local X) (hu : U ≤ X.full) :
    ω.len (U * Y.full) = ω.len U * W.r Y := by
  -- As for len_bundle_mul_cut on the left (C08.Core.Rotor).
  have h := (ω.len.local_im_iff (mono_incl X U)).mp (by
    rw [im_incl hu]
    exact (ω.local_full hx).of_le hu)
  have h' := ω.local_full_iff.mp h
  have e := ω.len.arr_of_mono (mono_incl X U) h
  have E := ω.len.arr_of_mono (hy.flat.mono_mul_id (mono_incl X U)) (by
    rw [src_mul, src_id]
    exact ω.local_full (h'.mul_right _))
  rw [LocLen.arr, im_incl hu] at e
  rw [LocLen.arr, im_mul, im_id, im_incl hu, src_mul, src_id] at E
  rw [E, e, mul_comm, ← ω.len_bundle_mul hy h']
  simpa using ω.len.obj_of_iso (iso_swap _ Y) (by simpa using h'.mul_right Y)

private theorem transport_right [EvalTheory] {R} (hr : F.Transport R)
    (h : W.Neutral Y) : (F.right Y).Transport R where
  loc_cross {p d} hp hd ω {B A} hc {n} hn w {m} hm := by
    rwₒ [right_fam, loc_right hF hp hd h.bundle A w hm,
      loc_right hF hp hd h.bundle B w (hm.preimage (by fun_prop)),
      hF.rf.cross_right h hp hd hc, ← comp_mul_id, ← comp_mul_id,
      ← sub_mul_arr, LocLen.arr, im_mul, im_id,
      eval_mul ω h.bundle ((W.place p).local_red hd (F.fam.S A w)),
      ← LocLen.arr, hr.loc_cross hp hd ω hc hn w hm, zero_mul]

end Right

omit hF

public theorem moveTheory : MoveTheory where
  mobile hF := {
    right := valid_right hF
    loc_right := fun hp hd _ h => loc_right hF hp hd h
    right_transport := fun hr _ h => transport_right hF hr h
    push := fun f _ => valid_push hF f
    loc_push := fun hp hd _ _ f _ => loc_push hF f hp hd
    push_transport := fun hr _ _ f _ => transport_push hF f hr
  }

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
