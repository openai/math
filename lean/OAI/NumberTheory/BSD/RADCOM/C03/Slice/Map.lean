module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Lift
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map

/-! Saturated slices under coherent maps. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
  {s : W.C.Slice} {A : W.C.Ob} {X Y : W.G.Cut}

namespace Map

theorem sat_iff (h : s.Valid) : V.Sat (F.c.slice s) ↔ W.Sat s := by
  constructor
  · intro v
    exact ⟨h,F.bundle_iff.mp v.host,F.bundle_iff.mp v.obj,
      (F.saturated_iff h.hi_le).mp (by rw [← h.hi_map F.c]; exact v.hi)⟩
  · intro w
    exact ⟨h.map _, F.bundle w.host, F.bundle w.obj,
      by rw [h.hi_map F.c]; exact F.saturated w.hi⟩

@[wt] theorem sat (h : W.Sat s) : V.Sat (F.c.slice s) :=
  (F.sat_iff h.valid).mpr h

theorem eta_slice (s : W.C.Slice) :
    V.η.slice (F.c.slice s) = F.g.slice (W.η.slice s) :=
  Slice.ext (F.eta_ob _) (F.eta_ob _) (F.eta_ob _) (F.eta_arr _) (F.eta_arr _)

theorem slice_slice (x : W.Reg A X) (y : W.Reg A Y) :
    F.c.slice (W.slice A X Y) = V.slice (F.c.ob A) (F.g.cut X) (F.g.cut Y) := by
  rw [slice, slice, F.c.slice_slice x.sat_le y.sat_le, F.cut_sat x, F.cut_sat y]

theorem ob_cell (x : W.Reg A X) (y : W.Reg A Y) :
    F.c.ob (W.cell A X Y) = V.cell (F.c.ob A) (F.g.cut X) (F.g.cut Y) :=
  congrArg Slice.obj (F.slice_slice x y)

theorem slice_preSlice (x : W.Reg A X) :
    F.c.slice (W.preSlice A X) = V.preSlice (F.c.ob A) (F.g.cut X) := by
  rw [preSlice, preSlice, F.c.slice_subSlice x.sat_le, F.cut_sat x]

theorem slice_postSlice (x : W.Reg A X) :
    F.c.slice (W.postSlice A X) = V.postSlice (F.c.ob A) (F.g.cut X) := by
  rw [postSlice, postSlice, F.c.slice_quotSlice x.sat_le, F.cut_sat x]

theorem slice_sliceLift {z : W.G.Slice} (v : z.Valid) (a : z.host = W.η.ob A)
    (l : W.Reg A z.lo) (u : W.Reg A z.hi) :
    F.c.slice (W.sliceLift A z) = V.sliceLift (F.c.ob A) (F.g.slice z) := by
  obtain ⟨p,q⟩ := sliceLift_spec v a l u
  have r := (F.sat p).sliceLift
  rw [F.eta_slice,q] at r
  exact r.symm

end Map

theorem Sat.map (h : W.Sat s) : V.Sat (F.c.slice s) := F.sat h

end OAI.NumberTheory.BSD.RADCOM.Coh
