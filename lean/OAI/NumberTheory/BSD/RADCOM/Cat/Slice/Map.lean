module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Wt
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

/-! Images of slices under exact or PP maps. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {D : Sheet} (F : C.Map D)

namespace Map
attribute [wt] host_slice mid_slice obj_slice

@[wt] theorem sliceDom_iff : F.SliceDom s ↔ F.Dom s.host ∧ F.Dom s.mid ∧ F.Dom s.obj := by
  constructor <;> exact fun ⟨a,b,c⟩ => ⟨a,b,c⟩

@[simp] theorem sliceDom [F.Total] (s : C.Slice) : F.SliceDom s := by wt

theorem slice_whole (h : F.Dom X) : F.slice X.whole = (F.ob X).whole := by
  unfold Ob.whole slice
  simp only [F.arr_id h]

theorem over_slice_of_valid (h : s.Over t f g) (ds : F.SliceDom s) (dt : F.SliceDom t)
    (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) :
    (F.slice s).Over (F.slice t) (F.arr f) (F.arr g) := by
  have ha := h.arr
  have hb := h.obj
  obtain ⟨r,hr,a,b⟩ := h.sq
  refine ⟨vs, vt, by wt, by wt, F.arr r, by wt, ?_,?_⟩
  · rwₒ [i_slice,i_slice,← arr_comp,a,arr_comp]
  · rwₒ [p_slice,p_slice,← arr_comp,b,arr_comp]

theorem same_slice_of_valid (h : s.Same t) (ds : F.SliceDom s) (dt : F.SliceDom t)
    (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) :
    (F.slice s).Same (F.slice t) := by
  have a := F.over_slice_of_valid h.over ds dt vs vt
  have b := F.over_slice_of_valid h.symm.over dt ds vt vs
  rw [F.arr_id ds.host,F.arr_id ds.obj] at a
  rw [F.arr_id dt.host,F.arr_id dt.obj] at b
  exact a.same (le_antisymm a.hi b.hi)

theorem subFlat_slice_of_valid (h : s.SubFlat t u)
    (ds : F.SliceDom s) (dt : F.SliceDom t) (du : F.SliceDom u)
    (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) (vu : (F.slice u).Valid) :
    (F.slice s).SubFlat (F.slice t) (F.slice u) := by
  obtain ⟨g,l,r⟩ := h.witness
  have d : F.SliceDom u.mid.whole := ⟨du.mid,du.mid,du.mid⟩
  have v : (F.slice u.mid.whole).Valid := by rw [slice_whole F du.mid]; wt
  have a := F.over_slice_of_valid l d ds v vs
  have b := F.over_slice_of_valid r d dt v vt
  rw [slice_whole F du.mid] at a b
  exact Slice.SubFlat.of_witness vu a b

section
variable [F.MidExact]

@[wt] theorem valid_slice (h : s.Valid) (d : F.SliceDom s) : (F.slice s).Valid :=
  ⟨F.arr_on h.i,F.arr_on h.p,F.mono_arr h.mono (by wt) (by wt),
    F.epi_arr h.epi (by wt) (by wt)⟩

theorem over_slice (h : s.Over t f g) (ds : F.SliceDom s) (dt : F.SliceDom t) :
    (F.slice s).Over (F.slice t) (F.arr f) (F.arr g) :=
  F.over_slice_of_valid h ds dt (by wt) (by wt)

theorem same_slice (h : s.Same t) (ds : F.SliceDom s) (dt : F.SliceDom t) :
    (F.slice s).Same (F.slice t) :=
  F.same_slice_of_valid h ds dt (F.valid_slice h.src ds) (F.valid_slice h.tgt dt)
end

section
variable [F.PP]

theorem cut_pull (h : s.Valid) (d : F.SliceDom s) (hu : U ≤ s.obj.full) :
    F.cut (s.pull U) = (F.slice s).pull (F.cut U) := by
  rwₒ [Slice.pull,Slice.pull,i_slice,p_slice,cut_map,cut_comap]

theorem cut_push (h : s.Valid) (d : F.SliceDom s) (hu : U ≤ s.host.full) :
    F.cut (s.push U) = (F.slice s).push (F.cut U) := by
  rwₒ [Slice.push,Slice.push,i_slice,p_slice,cut_map,cut_comap]

theorem cut_hi (h : s.Valid) (d : F.SliceDom s) : F.cut s.hi = (F.slice s).hi := by
  rwₒ [Slice.hi,Slice.hi,i_slice,cut_im]

theorem cut_lo (h : s.Valid) (d : F.SliceDom s) : F.cut s.lo = (F.slice s).lo := by
  rw [Slice.lo,F.cut_pull h d bot_le,cut_bot,Slice.pull_bot]

theorem flatten_slice (h : s.Flatten t u)
    (ds : F.SliceDom s) (dt : F.SliceDom t) (du : F.SliceDom u) :
    (F.slice s).Flatten (F.slice t) (F.slice u) := by
  apply (F.subFlat_slice_of_valid h.sub ds dt du (F.valid_slice h.fst ds)
    (F.valid_slice h.snd dt) (F.valid_slice h.tot du)).flat
  rw [← F.cut_hi h.snd dt, ← F.cut_hi h.tot du,h.hi,F.cut_pull h.fst ds]
  rw [h.mid]; exact h.snd.hi_le
end

end Map
namespace Slice

/-! Total functor wrappers. -/
variable [F.Total]

theorem Valid.map [F.MidExact] (h : s.Valid) : (F.slice s).Valid := by wt

theorem Over.map [F.MidExact] (h : Over s t f g) :
    Over (F.slice s) (F.slice t) (F.arr f) (F.arr g) :=
  F.over_slice h (by wt) (by wt)

theorem Span.map [F.MidExact] (h : Span s t f) :
    Span (F.slice s) (F.slice t) (F.arr f) :=
  (h.over.map F).span

theorem Same.map [F.MidExact] (h : Same s t) : Same (F.slice s) (F.slice t) :=
  F.same_slice h (by wt) (by wt)

variable [F.PP]

theorem Flatten.map (h : Flatten s t u) : Flatten (F.slice s) (F.slice t) (F.slice u) :=
  F.flatten_slice h (by wt) (by wt) (by wt)

theorem Valid.pull_map (h : s.Valid) (hu : U ≤ s.obj.full) :
    (F.slice s).pull (F.cut U) = F.cut (s.pull U) :=
  (F.cut_pull h (by wt) hu).symm

theorem Valid.push_map (h : s.Valid) (hu : U ≤ s.host.full) :
    (F.slice s).push (F.cut U) = F.cut (s.push U) :=
  (F.cut_push h (by wt) hu).symm

theorem Valid.hi_map (h : s.Valid) : (F.slice s).hi = F.cut s.hi := (F.cut_hi h (by wt)).symm

theorem Valid.lo_map (h : s.Valid) : (F.slice s).lo = F.cut s.lo := (F.cut_lo h (by wt)).symm

end Slice

namespace Map
open Slice

theorem slice_plus [F.StrictAdd] (hs : s.Valid) (ht : t.Valid)
    (ds : F.SliceDom s) (dt : F.SliceDom t) :
    F.slice (s ⊞ t) = F.slice s ⊞ F.slice t := by
  refine Slice.ext (F.ob_plus ds.host dt.host) (F.ob_plus ds.mid dt.mid)
    (F.ob_plus ds.obj dt.obj) ?_ ?_
  · rwₒ [i_slice,i_plus,i_plus,i_slice,i_slice,arr_plus]
  · rwₒ [p_slice,p_plus,p_plus,p_slice,p_slice,arr_plus]

theorem over_addator (hs : s.Valid) (ht : t.Valid)
    (ds : F.SliceDom s) (dt : F.SliceDom t)
    (vst : (F.slice (s ⊞ t)).Valid) (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) :
    Over (F.slice (s ⊞ t)) (F.slice s ⊞ F.slice t)
      (F.addator s.host t.host) (F.addator s.obj t.obj) := by
  refine ⟨vst, vs.plus vt, by wt, by wt, F.addator s.mid t.mid, by wt, ?_,?_⟩
  · rwₒ [i_slice,i_plus,i_plus,i_slice,i_slice,
      ← hs.i.tgt,← ht.i.tgt, addator_plus,hs.i.src,ht.i.src]
  · rwₒ [p_slice,p_plus,p_plus,p_slice,p_slice,
      ← hs.p.tgt,← ht.p.tgt, addator_plus,hs.p.src,ht.p.src]

section
variable [F.Total] [F.PP] [C.Ab] [D.Ab]

theorem slice_subSlice [F.StrictSub] (hu : U ≤ X.full) :
    F.slice (X.subSlice U) = (F.ob X).subSlice (F.cut U) := by
  have e := StrictSub.incl (F := F) X U (by wt) (by wt) hu
  have es := congrArg Arr.src e
  rw [src_arr,Ob.src_incl,Ob.src_incl] at es
  refine Slice.ext rfl es es e ?_
  rwₒ [p_slice,Ob.p_subSlice,Ob.p_subSlice,arr_id,es]

theorem slice_quotSlice [F.StrictQuot] (hu : U ≤ X.full) :
    F.slice (X.quotSlice U) = (F.ob X).quotSlice (F.cut U) := by
  have e := StrictQuot.proj (F := F) X U (by wt) (by wt) hu
  have et := congrArg Arr.tgt e
  rw [tgt_arr,Ob.tgt_proj,Ob.tgt_proj] at et
  exact Slice.ext rfl rfl et (F.arr_id (by wt)) e

theorem slice_slice [F.StrictSub] [F.StrictQuot] (hu : U ≤ X.full) (hv : V ≤ X.full) :
    F.slice (X.slice U V) = (F.ob X).slice (F.cut U) (F.cut V) := by
  have e := StrictSub.incl (F := F) X V (by wt) (by wt) hv
  have es := congrArg Arr.src e
  rw [src_arr,Ob.src_incl,Ob.src_incl] at es
  have e' : F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) := by
    rwₒ [Ob.cls, StrictQuot.proj, es, cut_comap, e]
    rfl
  have et := congrArg Arr.tgt e'
  rw [tgt_arr,Ob.tgt_cls,Ob.tgt_cls] at et
  exact Slice.ext rfl es et e e'

end
end Map
end OAI.NumberTheory.BSD.RADCOM.Sheet
