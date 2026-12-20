module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs

/-! Map slices by a sheet functor. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
variable {C D : Sheet} (F : C.Map D)

def slice (s : C.Slice) : D.Slice :=
  ⟨F.ob s.host, F.ob s.mid, F.ob s.obj, F.arr s.i, F.arr s.p⟩

structure SliceDom (s : C.Slice) : Prop where
  host : F.Dom s.host
  mid : F.Dom s.mid
  obj : F.Dom s.obj

@[simp] theorem host_slice (s : C.Slice) :
    (F.slice s).host = F.ob s.host := rfl

@[simp] theorem mid_slice (s : C.Slice) :
    (F.slice s).mid = F.ob s.mid := rfl

@[simp] theorem obj_slice (s : C.Slice) :
    (F.slice s).obj = F.ob s.obj := rfl

@[simp] theorem i_slice (s : C.Slice) :
    (F.slice s).i = F.arr s.i := rfl

@[simp] theorem p_slice (s : C.Slice) :
    (F.slice s).p = F.arr s.p := rfl


end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
