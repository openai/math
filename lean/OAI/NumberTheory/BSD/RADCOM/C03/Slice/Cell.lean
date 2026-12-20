module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Lift

/-!
# Cell comparisons

Interval bundles of sliced bundles are themselves cells in the ambient
bundle, up to isomorphism. In particular along a strict monomorphism or
an epimorphism.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Slice
variable {W : Coh} {s : W.C.Slice} {A B : W.C.Ob} {X Y : W.G.Cut}

namespace Sat
variable (h : W.Sat s)
include h

theorem cell_iso_pull (x : W.Reg s.obj X) (y : W.Reg s.obj Y) (l : X ≤ Y) :
    ∃ g, (g :ₒ W.cell s.obj X Y ⟶
        W.cell s.host ((W.η.slice s).pull X) ((W.η.slice s).pull Y)) ∧ g.Iso := by
  have t := x.slice y l
  obtain ⟨g,o,i⟩ := (h.thenDo t rfl).over_slice
  have e := (h.valid.flatten t.valid rfl).map W.η
  rw [e.lo,e.hi,x.eta_lo_slice y l,x.eta_hi_slice y l] at o
  exact ⟨g, o.obj, i⟩

theorem cell_iso_push (x : W.Reg s.host X) (y : W.Reg s.host Y)
    (lo : (W.η.slice s).lo ≤ X) (l : X ≤ Y) (hi : Y ≤ (W.η.slice s).hi) :
    ∃ g, (g :ₒ W.cell s.obj ((W.η.slice s).push X) ((W.η.slice s).push Y) ⟶
        W.cell s.host X Y) ∧ g.Iso := by
  have p := h.cell_iso_pull (h.reg_push x) (h.reg_push y) ((W.η.slice s).push_mono l)
  rwa [h.eta.pull_push lo (l.trans hi),h.eta.pull_push (lo.trans l) hi] at p

end Sat

/-- Compare cells along a saturated mono/epi span. -/
theorem Reg.cell_iso_span {M} (x : W.Reg A X) (y : W.Reg A Y) (l : X ≤ Y)
    {i p : W.C.Arr} (hi : i :ₒ M ⟶ B) (hp : p :ₒ M ⟶ A) (m : i.Mono) (e : p.Epi)
    (c : W.Saturated B i.im) (b : W.Bundle B) :
    ∃ g, (g :ₒ W.cell A X Y ⟶ W.cell B
        ((W.η.arr i).map ((W.η.arr p).comap X))
        ((W.η.arr i).map ((W.η.arr p).comap Y))) ∧ g.Iso := by
  have h : W.Sat ⟨B,M,A,i,p⟩ := ⟨⟨hi,hp,m,e⟩,b,x.bundle,c⟩
  exact h.cell_iso_pull x y l

theorem Reg.cell_iso_mono (x : W.Reg A X) (y : W.Reg A Y) (l : X ≤ Y)
    {i : W.C.Arr} (hi : i :ₒ A ⟶ B) (m : i.Mono) (c : W.Saturated B i.im)
    (b : W.Bundle B) :
    ∃ g, (g :ₒ W.cell A X Y ⟶ W.cell B ((W.η.arr i).map X) ((W.η.arr i).map Y)) ∧
      g.Iso := by
  have h := x.cell_iso_span y l hi (by wt) m A.epi_id c b
  rwa [Sheet.Map.arr_id, Ob.comap_id, Ob.comap_id, inf_eq_left.mpr x.le,
    inf_eq_left.mpr y.le] at h
  wt

theorem Reg.cell_iso_epi (x : W.Reg A X) (y : W.Reg A Y) (l : X ≤ Y)
    {p : W.C.Arr} (hp : p :ₒ B ⟶ A) (e : p.Epi) (b : W.Bundle B) :
    ∃ g, (g :ₒ W.cell A X Y ⟶ W.cell B ((W.η.arr p).comap X) ((W.η.arr p).comap Y)) ∧
      g.Iso := by
  have h := x.cell_iso_span y l (by wt) hp B.mono_id e (by rw [Ob.im_id]; wt) b
  rwₒ [Sheet.Map.arr_id, Ob.map_id, Ob.map_id, inf_of_le_left, inf_of_le_left] at h
  exact h

end OAI.NumberTheory.BSD.RADCOM.Coh
