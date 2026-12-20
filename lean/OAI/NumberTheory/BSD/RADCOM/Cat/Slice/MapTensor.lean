module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-! Monoidal functors commute with tensor product of slices. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open Slice
variable {C D : Sheet} [C.Tensor] [D.Tensor]
  (F : C.Map D) [F.Sym] {s t : C.Slice}

theorem over_split (h : s.Valid) (k : t.Valid)
    (a : F.SliceDom s) (b : F.SliceDom t)
    (v : (F.slice (s*t)).Valid) (w : (F.slice s * F.slice t).Valid) :
    Over (F.slice (s*t)) (F.slice s * F.slice t)
      (F.split s.host t.host) (F.split s.obj t.obj) :=
  ⟨v,w,by wt,by wt,F.split s.mid t.mid,by wt,
    (F.split_nat_on h.i k.i a.mid a.host b.mid b.host).symm,
    (F.split_nat_on h.p k.p a.mid a.obj b.mid b.obj).symm⟩

variable [F.StrictMul]

theorem slice_one : F.slice 1 = 1 :=
  Slice.ext F.ob_one F.ob_one F.ob_one F.arr_one F.arr_one

theorem slice_mul (h : s.Valid) (k : t.Valid)
    (a : F.SliceDom s) (b : F.SliceDom t) :
    F.slice (s*t) = F.slice s * F.slice t := by
  refine Slice.ext (F.ob_mul a.host b.host) (F.ob_mul a.mid b.mid)
    (F.ob_mul a.obj b.obj) ?_ ?_
  · rwₒ [i_slice,i_mul,i_mul,i_slice,i_slice,arr_mul]
  · rwₒ [p_slice,p_mul,p_mul,p_slice,p_slice,arr_mul]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
