module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Map

/-!
# Whiskering a slice

`postHost` embeds the host; `postObj` quotients out the slice;
`preMid` changes the middle object.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
variable {C : Sheet} {s t : C.Slice} {f g : C.Arr}

def postHost (s : C.Slice) (f : C.Arr) : C.Slice :=
  { s with host := f.tgt, i := f ⊚ s.i }

def postObj (s : C.Slice) (f : C.Arr) : C.Slice :=
  { s with obj := f.tgt, p := f ⊚ s.p }

def preMid (s : C.Slice) (f : C.Arr) : C.Slice :=
  { s with mid := f.src, i := s.i ⊚ f, p := s.p ⊚ f }

section
variable (s : C.Slice) (f : C.Arr)
@[simp, wt] theorem host_postHost : (s.postHost f).host = f.tgt := rfl
@[simp, wt] theorem mid_postHost : (s.postHost f).mid = s.mid := rfl
@[simp, wt] theorem obj_postHost : (s.postHost f).obj = s.obj := rfl
@[simp] theorem i_postHost : (s.postHost f).i = f ⊚ s.i := rfl
@[simp] theorem p_postHost : (s.postHost f).p = s.p := rfl

@[simp, wt] theorem host_postObj : (s.postObj f).host = s.host := rfl
@[simp, wt] theorem mid_postObj : (s.postObj f).mid = s.mid := rfl
@[simp, wt] theorem obj_postObj : (s.postObj f).obj = f.tgt := rfl
@[simp] theorem i_postObj : (s.postObj f).i = s.i := rfl
@[simp] theorem p_postObj : (s.postObj f).p = f ⊚ s.p := rfl

@[simp, wt] theorem host_preMid : (s.preMid f).host = s.host := rfl
@[simp, wt] theorem mid_preMid : (s.preMid f).mid = f.src := rfl
@[simp, wt] theorem obj_preMid : (s.preMid f).obj = s.obj := rfl
@[simp] theorem i_preMid : (s.preMid f).i = s.i ⊚ f := rfl
@[simp] theorem p_preMid : (s.preMid f).p = s.p ⊚ f := rfl
end


section
variable (s : C.Slice) (f g : C.Arr)

theorem postHost_comp : (s.postHost f).postHost g = s.postHost (g ⊚ f) :=
  Slice.ext rfl rfl rfl (Arr.comp_assoc ..).symm rfl

theorem postObj_comp : (s.postObj f).postObj g = s.postObj (g ⊚ f) :=
  Slice.ext rfl rfl rfl rfl (Arr.comp_assoc ..).symm

theorem preMid_comp : (s.preMid f).preMid g = s.preMid (f ⊚ g) :=
  Slice.ext rfl rfl rfl (Arr.comp_assoc ..) (Arr.comp_assoc ..)

theorem pull_postHost (U : C.Cut) : (s.postHost f).pull U = f.map (s.pull U) :=
  Arr.map_comp ..

theorem lo_postHost : (s.postHost f).lo = f.map s.lo := s.pull_postHost f ⊥

theorem hi_postHost : (s.postHost f).hi = f.map s.hi := Arr.im_comp ..

theorem push_postObj (U : C.Cut) : (s.postObj f).push U = f.map (s.push U) :=
  Arr.map_comp ..

@[simp] theorem hi_postObj : (s.postObj f).hi = s.hi := rfl
end

namespace Valid
variable (h : s.Valid)
include h

theorem postHost_id : s.postHost s.host.id = s :=
  Slice.ext rfl rfl rfl (Arr.id_comp h.i.tgt) rfl

theorem postObj_id : s.postObj s.obj.id = s :=
  Slice.ext rfl rfl rfl rfl (Arr.id_comp h.p.tgt)

theorem preMid_id : s.preMid s.mid.id = s :=
  Slice.ext rfl rfl rfl (Arr.comp_id h.i.src) (Arr.comp_id h.p.src)

section host
variable (a : f.src = s.host)
include a

@[wt] theorem postHost (m : f.Mono) : (s.postHost f).Valid :=
  ⟨by rw [i_postHost]; wt, h.p, m.comp h.mono (by wt), h.epi⟩

theorem push_postHost (U : C.Cut) : (s.postHost f).push U = s.push (f.comap U) := by
  rwₒ [push, i_postHost, Arr.comap_comp, p_postHost, push]

theorem over_postHost (m : f.Mono) : Over s (s.postHost f) f s.obj.id :=
  ⟨h,h.postHost a m,by wt,by wt,s.mid.id,by wt,
    by rwₒ [i_postHost, Arr.comp_id],
    by rwₒ [p_postHost, Arr.id_comp, Arr.comp_id]⟩

end host
section obj
variable (a : f.src = s.obj)
include a

@[wt] theorem postObj (e : f.Epi) : (s.postObj f).Valid :=
  ⟨h.i, by rw [p_postObj]; wt, h.mono, e.comp h.epi (by wt)⟩

theorem pull_postObj (U : C.Cut) : (s.postObj f).pull U = s.pull (f.comap U) := by
  rwₒ [pull, p_postObj, Arr.comap_comp, i_postObj, pull]

theorem lo_postObj : (s.postObj f).lo = s.pull f.ker := h.pull_postObj a ⊥

theorem lo_postObj_iso (i : f.Iso) : (s.postObj f).lo = s.lo := by
  rw [h.lo_postObj a, i.mono.ker, pull_bot]

theorem over_postObj (e : f.Epi) : Over s (s.postObj f) s.host.id f :=
  ⟨h,h.postObj a e,by wt,by wt,s.mid.id,by wt,
    by rwₒ [i_postObj, Arr.id_comp, Arr.comp_id],
    by rwₒ [p_postObj, Arr.comp_id]⟩

end obj
section mid
variable (a : f.tgt = s.mid)
include a

@[wt] theorem preMid (i : f.Iso) : (s.preMid f).Valid :=
  ⟨by rw [i_preMid]; wt, by rw [p_preMid]; wt,
    h.mono.comp i.mono (by wt), h.epi.comp i.epi (by wt)⟩

theorem same_preMid (i : f.Iso) : Same (s.preMid f) s := by
  refine Over.same (X := s.host) (Y := s.obj) ?_ ?_
  · exact ⟨h.preMid a i, h, by wt, by wt, f, by wt,
      by rwₒ [i_preMid, Arr.id_comp], by rwₒ [p_preMid, Arr.id_comp]⟩
  · rwₒ [hi,i_preMid,i.epi.im_comp,hi]

end mid
end Valid

theorem Same.exists_preMid (h : Same s t) :
    ∃ f : C.Arr, (f :ₒ s.mid ⟶ t.mid) ∧ f.Iso ∧ s = t.preMid f := by
  have hs := h.src
  have ht := h.tgt
  obtain ⟨f,a,m,n⟩ := h.over.sq
  rwₒ [Arr.id_comp] at m n
  refine ⟨f,a,⟨?_,?_⟩,Slice.ext h.host a.src.symm h.obj m n⟩
  · apply Arr.Mono.of_comp (g := t.i)
    rw [← m]
    exact hs.mono
  · obtain ⟨g,b,q,-⟩ := h.symm.over.sq
    rwₒ [Arr.id_comp] at q
    have : f ⊚ g = t.mid.id := by
      apply ht.mono.cancel (by wt) (by wt)
      rwₒ [Arr.comp_id,← Arr.comp_assoc, ← m, ← q]
    apply Arr.Epi.of_comp (f := g)
    rw [this]
    exact t.mid.epi_id

end OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open Slice
variable {C D : Sheet} (F : C.Map D) {s : C.Slice} {f : C.Arr}
  (h : s.Valid) (d : F.SliceDom s)
include h d

theorem slice_postHost (a : f.src = s.host) (df : F.Dom f.tgt) :
    F.slice (s.postHost f) = (F.slice s).postHost (F.arr f) :=
  Slice.ext (by simp) rfl rfl (by rwₒ [i_slice,i_postHost,i_postHost,i_slice,arr_comp]) rfl

theorem slice_postObj (a : f.src = s.obj) (df : F.Dom f.tgt) :
    F.slice (s.postObj f) = (F.slice s).postObj (F.arr f) :=
  Slice.ext rfl rfl (by simp) rfl (by rwₒ [p_slice,p_postObj,p_postObj,p_slice,arr_comp])

theorem slice_preMid (a : f.tgt = s.mid) (df : F.Dom f.src) :
    F.slice (s.preMid f) = (F.slice s).preMid (F.arr f) :=
  Slice.ext rfl (by simp) rfl
    (by rwₒ [i_slice,i_preMid,i_preMid,i_slice,arr_comp])
    (by rwₒ [p_slice,p_preMid,p_preMid,p_slice,arr_comp])

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
