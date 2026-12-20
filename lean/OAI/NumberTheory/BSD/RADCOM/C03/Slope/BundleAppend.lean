module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Cell
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral

/-!
# Slope law on an appended segment

Appending a segment in Y at a segment X→X' means tracing
`X*full ⊔ X'*Y`. The slope law on such a segment is computed by projecting
across a degree-modular diamond to the intrinsic rectangular cell.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

open scoped Deg.Segment in
/-- Diamond move at equality of degree supermodularity. -/
lemma Deg.Good.seg_project {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
    [TopologicalSpace L] {D : Deg L ℝ} (h : D.Good) {x y}
    (hx : D.Reg x) (hy : D.Reg y)
    (he : D.deg x + D.deg y = D.deg (x ⊔ y) + D.deg (x ⊓ y)) :
    D.seg x (x ⊔ y) = D.seg (x ⊓ y) y := by
  have l := h.segment (h.inf hx hy) hy inf_le_right
  have r := h.segment hx (h.sup hx hy) le_sup_left
  refine Deg.slope_congr fun t => ?_
  rw [l.H_interval, r.H_interval]
  apply le_antisymm
  · rw [sub_le_iff_le_add, r.H_le_iff]
    rintro z ⟨hz, xz, zy⟩
    have e : D.score t x + D.score t y = D.score t (x ⊔ y) + D.score t (x ⊓ y) := by
      unfold Deg.score
      linear_combination he + t * (len_val x y)
    have i := h.score_supermod hz hy t
    rw [le_antisymm (sup_le zy le_sup_right) (sup_le_sup xz le_rfl)] at i
    have j := l.score_le ⟨h.inf hz hy, inf_le_inf xz le_rfl, inf_le_right⟩ t
    linear_combination i + j - e
  · rw [sub_le_iff_le_add, l.H_le_iff]
    rintro z ⟨hz, xz, zy⟩
    have i := h.score_supermod hx hz t
    rw [le_antisymm (inf_le_inf le_rfl zy) (le_inf inf_le_left xz)] at i
    have j := r.score_le ⟨h.sup hx hz, le_sup_left, sup_le_sup le_rfl zy⟩ t
    linear_combination i + j

namespace Coh
open Sheet

variable {W : Coh} [W.Metric] {A B : W.C.Ob} {X X' Y Y' : W.G.Cut}

lemma Isom.seg_map {f} (i : W.Isom A B f) (x : W.Reg A X) (x' : W.Reg A X') (a : X ≤ X') :
    (W.D B).seg (f.map X) (f.map X') = (W.D A).seg X X' := by
  rw [← (i.reg_map x).slope_cell (i.reg_map x') (f.map_mono a), ← x.slope_cell x' a]
  have h := W.lift_on A B f
  have k := x.cell_iso_mono x' a h i.iso_lift.mono
    (by rw [i.iso_lift.epi.im, h.tgt]; wt) i.right
  rw [i.eta_lift] at k
  obtain ⟨_, g, e⟩ := k
  exact (W.slope_iso (x.cell x' a) g e).symm

namespace Reg
variable [W.Strict] [W.TensorCompat] (x : W.Reg A X) (x' : W.Reg A X')
  (y : W.Reg B Y) (y' : W.Reg B Y') (a : X ≤ X') (b : Y ≤ Y')
include x x' y y' a b

lemma seg_mul :
    (W.D (A*B)).seg (X*Y' ⊔ X'*Y) (X'*Y') =
      (W.D A).seg X X' * (W.D B).seg Y Y' := by
  have l := (x.mul y').sup (x'.mul y)
  have r := x'.mul y'
  have c := sup_le (mul_le_mul_left a _) (mul_le_mul_right b _)
  rw [← l.slope_cell r c, ← x.slope_cell x' a, ← y.slope_cell y' b,
    ← W.slope_mul (x.cell x' a) (y.cell y' b)]
  obtain ⟨_, g, i⟩ := x.cell_iso_mul x' y y' a b
  exact W.slope_iso (l.cell r c) g i

lemma seg_mul_append_aux {Z} (z : W.Reg B Z) (c : Y' ≤ Z) :
    (W.D (A*B)).seg (X*Z ⊔ X'*Y) (X*Z ⊔ X'*Y') =
      (W.D A).seg X X' * (W.D B).seg Y Y' := by
  have wol := mul_le_mul_right b X'
  have meet : (X*Z ⊔ X'*Y) ⊓ (X'*Y') = X*Y' ⊔ X'*Y := by
    rw [sup_comm, sup_inf_assoc_of_le _ wol, x.inf_ells x' y' z a c, sup_comm]
  have join : (X*Z ⊔ X'*Y) ⊔ (X'*Y') = X*Z ⊔ X'*Y' := by
    rw [sup_assoc, sup_eq_right.mpr wol]
  have l := (x.mul z).sup (x'.mul y)
  rw [← x.seg_mul x' y y' a b, ← meet, ← join]
  refine l.bundle.good.seg_project l (x'.mul y') ?_
  simp only [meet, join, D_deg]
  rw [x.deg_ells x' y z a (b.trans c), x.deg_ells x' y' z a c, x.deg_ells x' y y' a b]
  ring

lemma seg_mul_append :
    (W.D (A*B)).seg (X*(W.η.ob B).full ⊔ X'*Y) (X*(W.η.ob B).full ⊔ X'*Y') =
      (W.D A).seg X X' * (W.D B).seg Y Y' :=
  x.seg_mul_append_aux x' y y' a b y.bundle.reg_full y'.le

end Reg
end Coh
end OAI.NumberTheory.BSD.RADCOM
