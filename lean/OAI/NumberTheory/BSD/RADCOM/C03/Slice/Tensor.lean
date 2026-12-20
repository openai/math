module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.MapTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus

/-!
# Saturated slice calculus

Compatibility with plus and tensor. Rectangular cell formulae,
including degree and saturation of L-shapes.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Slice
variable {W : Coh} {s t : W.C.Slice} {A B : W.C.Ob}

namespace Sat

@[wt] theorem plus (h : W.Sat s) (k : W.Sat t) : W.Sat (s ⊞ t) := by
  refine ⟨h.valid.plus k.valid, h.host.plus k.host, h.obj.plus k.obj, ?_⟩
  rw [h.valid.hi_plus k.valid]
  exact h.hi.box k.hi

theorem eta_plus [W.Strict] (h : W.Sat s) (k : W.Sat t) :
    W.η.slice (s ⊞ t) = W.η.slice s ⊞ W.η.slice t :=
  W.η.slice_plus h.valid k.valid (by wt) (by wt)

@[wt] theorem mul (h : W.Sat s) (k : W.Sat t) : W.Sat (s * t) := by
  refine ⟨h.valid.mul_flat k.valid h.host.flat k.mid.flat,
    h.host.mul k.host, h.obj.mul k.obj, ?_⟩
  rw [hi_mul]
  exact h.hi.mul k.hi h.host k.host

theorem eta_mul [W.Strict] (h : W.Sat s) (k : W.Sat t) :
    W.η.slice (s*t) = W.η.slice s * W.η.slice t :=
  W.η.slice_mul h.valid k.valid (by wt) (by wt)

theorem cell_iso (h : W.Sat s) :
    ∃ g, (g :ₒ W.cell s.host (W.η.slice s).lo (W.η.slice s).hi ⟶ s.obj) ∧ g.Iso := by
  obtain ⟨g,o,i⟩ := h.over_slice
  exact ⟨g.inv, ⟨by rwₒ [Arr.src_inv, o.obj.tgt, obj_slice],
    by rwₒ [Arr.tgt_inv, o.obj.src]⟩, i.inv⟩

end Sat

namespace Reg
variable [W.Strict] {X X' Y Y' : W.G.Cut}

theorem cell_iso_mul (x : W.Reg A X) (x' : W.Reg A X') (y : W.Reg B Y) (y' : W.Reg B Y')
    (a : X ≤ X') (b : Y ≤ Y') :
    ∃ g, (g :ₒ W.cell (A*B) (X*Y' ⊔ X'*Y) (X'*Y') ⟶ W.cell A X X' * W.cell B Y Y') ∧ g.Iso := by
  have p := x.slice x' a
  have q := y.slice y' b
  have h := (p.mul q).cell_iso
  rw [p.eta_mul q,hi_mul,p.eta.lo_mul q.eta,
    x.eta_lo_slice x' a,x.eta_hi_slice x' a,y.eta_lo_slice y' b,y.eta_hi_slice y' b] at h
  exact h

theorem cell_iso_mul_full (x : W.Reg A X) (x' : W.Reg A X') (a : X ≤ X') (b : W.Bundle B) :
    ∃ g, (g :ₒ W.cell (A*B) (X * (W.η.ob B).full) (X' * (W.η.ob B).full) ⟶
      W.cell A X X' * B) ∧ g.Iso := by
  have p := x.slice x' a
  have h := (p.mul b.whole).cell_iso
  rw [p.eta_mul b.whole, eta_whole, hi_mul, p.eta.lo_mul_whole,
    x.eta_lo_slice x' a, x.eta_hi_slice x' a, Ob.hi_whole] at h
  exact h

theorem cell_iso_full_mul (y : W.Reg B Y) (y' : W.Reg B Y') (b : Y ≤ Y') (a : W.Bundle A) :
    ∃ g, (g :ₒ W.cell (A*B) ((W.η.ob A).full * Y) ((W.η.ob A).full * Y') ⟶
      A * W.cell B Y Y') ∧ g.Iso := by
  have p := y.slice y' b
  have h := (a.whole.mul p).cell_iso
  rw [a.whole.eta_mul p, eta_whole, hi_mul, p.eta.lo_whole_mul,
    y.eta_lo_slice y' b, y.eta_hi_slice y' b, Ob.hi_whole] at h
  exact h

theorem cell_iso_plus (x : W.Reg A X) (x' : W.Reg A X') (y : W.Reg B Y) (y' : W.Reg B Y')
    (a : X ≤ X') (b : Y ≤ Y') :
    ∃ g, (g :ₒ W.cell (A ⊞ B) ((W.η.ob A).box (W.η.ob B) X Y)
      ((W.η.ob A).box (W.η.ob B) X' Y') ⟶ W.cell A X X' ⊞ W.cell B Y Y') ∧ g.Iso := by
  have p := x.slice x' a
  have q := y.slice y' b
  have h := (p.plus q).cell_iso
  rw [p.eta_plus q,p.eta.hi_plus q.eta,p.eta.lo_plus q.eta,
    x.eta_lo_slice x' a,x.eta_hi_slice x' a,y.eta_lo_slice y' b,y.eta_hi_slice y' b] at h
  exact h

variable (x : W.Reg A X) (x' : W.Reg A X') (y : W.Reg B Y) (y' : W.Reg B Y')
  (a : X ≤ X') (b : Y ≤ Y')
include x x' y y' a b

theorem sat_ells :
    W.sat (A*B) (X*Y' ⊔ X'*Y) = W.sat A X * W.sat B Y' ⊔ W.sat A X' * W.sat B Y := by
  have p := x.slice x' a
  have q := y.slice y' b
  have h := (p.mul q).sat_lo
  rw [p.eta_mul q,p.eta.lo_mul q.eta,p.valid.lo_mul q.valid,
    x.eta_lo_slice x' a,x.eta_hi_slice x' a,y.eta_lo_slice y' b,y.eta_hi_slice y' b,
    x.lo_slice x' a,x'.hi_slice,y.lo_slice y' b,y'.hi_slice] at h
  exact h

theorem sat_sup_ells :
    W.sat (A*B) (X*Y' ⊔ X'*Y) = W.sat (A*B) (X*Y') ⊔ W.sat (A*B) (X'*Y) := by
  rw [x.sat_ells x' y y' a b, x.sat_mul y', x'.sat_mul y]

theorem deg_ells :
    W.deg (A*B) (X*Y' ⊔ X'*Y) =
      W.deg (A*B) (X*Y') + W.deg (A*B) (X'*Y) - W.deg (A*B) (X*Y) := by
  obtain ⟨g,p,i⟩ := x.cell_iso_mul x' y y' a b
  have h := W.d_iso p i
  have l : X*Y' ⊔ X'*Y ≤ X'*Y' := sup_le (mul_le_mul_left a _) (mul_le_mul_right b _)
  rw [((x.mul y').sup (x'.mul y)).d_cell (x'.mul y') l,x'.deg_mul y',
    W.d_mul (x.cell x' a), x.r_cell x' a, x.d_cell x' a, y.r_cell y' b, y.d_cell y' b] at h
  rw [x.deg_mul y', x'.deg_mul y, x.deg_mul y]
  linarith only [h]

omit [W.Strict] in
theorem inf_ells : X*Y' ⊓ X'*Y = X*Y := by
  rw [Cut.mul_inf_mul_cut x.le x'.le y'.le y.le, inf_eq_left.mpr a, inf_eq_right.mpr b]

theorem inf_ells_sat :
    W.sat A X * W.sat B Y' ⊓ W.sat A X' * W.sat B Y = W.sat A X * W.sat B Y := by
  rw [← x.sat_mul y', ← x'.sat_mul y, ← x.sat_mul y,
    ← (x.mul y').sat_inf (x'.mul y), x.inf_ells x' y y' a b]

end Reg

namespace Saturated
variable [W.Strict] {X X' Y Y' : W.C.Cut}
  (x : W.Saturated A X) (x' : W.Saturated A X')
  (y : W.Saturated B Y) (y' : W.Saturated B Y')
  (a : X ≤ X') (b : Y ≤ Y') (ha : W.Bundle A) (hb : W.Bundle B)
include x x' y y' a b ha hb

theorem ells : W.Saturated (A*B) (X*Y' ⊔ X'*Y) := by
  have p := ha.reg x.le
  have p' := ha.reg x'.le
  have q := hb.reg y.le
  have q' := hb.reg y'.le
  have h := ((p.mul q').sup (p'.mul q)).saturated
  rwa [p.sat_ells p' q q' (W.η.cut_mono a) (W.η.cut_mono b), x.sat_eq rfl,
    x'.sat_eq rfl, y.sat_eq rfl, y'.sat_eq rfl] at h

theorem inf_ells : X*Y' ⊓ X'*Y = X*Y := by
  have h := (ha.reg x.le).inf_ells_sat (ha.reg x'.le) (hb.reg y.le) (hb.reg y'.le)
    (W.η.cut_mono a) (W.η.cut_mono b)
  rwa [x.sat_eq rfl, x'.sat_eq rfl, y.sat_eq rfl, y'.sat_eq rfl] at h

end Saturated
end OAI.NumberTheory.BSD.RADCOM.Coh
