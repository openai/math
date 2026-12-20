module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Biexact
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

/-! # Length on rectangles -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR Cut Arr

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
  {U V W : C.Cut} {X Y : C.Ob}

theorem ProductLength.ofArr [C.Reg] (h1 : len (1 : C.Arr) = 1)
    (h : ∀ f g : C.Arr, len (f * g) = len f * len g) : C.ProductLength where
  len_one := by
    rw [← Ob.full_one, Ob.len_full, ← Ob.len_id, Ob.id_one, h1]
  len_mul hu hv := by
    rw [← Ob.im_incl hu, ← Ob.im_incl hv, ← im_mul, len_im, h, len_im, len_im]

variable [C.ProductLength]

theorem Cut.len_one : len (1 : C.Cut) = 1 := ProductLength.len_one
theorem Cut.len_mul (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (U * V) = len U * len V := ProductLength.len_mul hu hv

theorem Ob.rk_one : (1 : C.Ob).rk = 1 := by
  rw [← len_full, full_one, Cut.len_one]

theorem Ob.rk_mul (X Y : C.Ob) : (X * Y).rk = X.rk * Y.rk := by
  rw [← len_full, full_mul, Cut.len_mul le_rfl le_rfl, len_full, len_full]

theorem Arr.len_one : len (1 : C.Arr) = 1 := by
  rw [← Ob.id_one, Ob.len_id, Ob.rk_one]

theorem Arr.len_mul (f g : C.Arr) : len (f * g) = len f * len g := by
  rw [← len_im, im_mul, Cut.len_mul f.im_le_full g.im_le_full, len_im, len_im]

namespace Cut

theorem gap_mul_right (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    gap (U * W) (V * W) = gap U V * len W := by
  rw [gap_eq_sup, ← sup_mul_cut, Cut.len_mul (sup_le hu hv) hw,
    Cut.len_mul hv hw, gap_eq_sup, sub_mul]

theorem gap_mul_left (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    gap (U * V) (U * W) = len U * gap V W := by
  rw [gap_eq_sup, ← mul_sup_cut, Cut.len_mul hu (sup_le hv hw),
    Cut.len_mul hu hw, gap_eq_sup, mul_sub]

theorem dist_mul_right (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    dist (U * W) (V * W) = dist U V * len W := by
  rw [dist_eq, d1_eq, gap_mul_right hu hv hw, gap_mul_right hv hu hw,
    dist_eq, d1_eq, add_mul]

theorem dist_mul_left (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    dist (U * V) (U * W) = len U * dist V W := by
  rw [dist_eq, d1_eq, gap_mul_left hu hv hw, gap_mul_left hu hw hv,
    dist_eq, d1_eq, mul_add]

end Cut

variable [C.Ranked]

theorem ProductLength.biexact : C.Biexact :=
  biexact_of_len_mul Arr.len_mul

theorem ProductLength.flatRects : C.FlatRects where
  inf_mul hu hv hw := by
    apply eq_of_len_eq
    · exact le_inf (mul_le_mul' inf_le_left le_rfl) (mul_le_mul' inf_le_right le_rfl)
    · have h := gap_mul_right hu hv hw
      rw [gap_eq, gap_eq, sub_mul, ← Cut.len_mul hu hw] at h
      rw [Cut.len_mul (inf_le_left.trans hu) hw]
      exact (sub_right_inj.mp h).symm
  comap_mul {f Y U V} hu hv := by
    apply eq_of_len_eq
    · refine le_inf (mul_le_mul' (f.comap_le_full _) le_rfl) ?_
      simpa [Ob.comap_id, inf_of_le_left hv] using mul_le_comap_mul f Y.id U V
    · have hs : f.src.full * V ≤ (f * Y.id).src.full := by
        rw [src_mul, Ob.src_id]; exact mul_le_full le_rfl hv
      have h := (f * Y.id).gap_map hs (U * V)
      rw [map_mul_id le_rfl hv, gap_mul_right (map_le_full ..) hu hv,
        f.gap_map le_rfl, gap_eq, gap_eq, inf_of_le_right (f.comap_le_full _),
        sub_mul, ← Cut.len_mul le_rfl hv] at h
      rw [Cut.len_mul (f.comap_le_full _) hv]
      exact sub_right_inj.mp h

end OAI.NumberTheory.BSD.RADCOM.Sheet
