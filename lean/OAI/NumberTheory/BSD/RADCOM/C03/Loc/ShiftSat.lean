module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LineSat
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Strict

/-!
# Shift on rational cuts and arrows

Saturation, degree, intervals, poles.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Strict] (v : W.Place) (t : ℝ)
  {A B : W.C.Ob} {U : W.C.Cut} {X : W.G.Cut} {g : W.G.Arr}

@[wt] theorem Host.shift (h : W.Host A X) :
    W.Host (v.shift t A) X :=
  (v.isLine t).host_mul.mpr h

theorem Place.host_shift :
    W.Host (v.shift t A) X ↔ W.Host A X :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

@[wt] theorem Reg.shift (h : W.Reg A X) :
    W.Reg (v.shift t A) X :=
  (v.isLine t).reg h

theorem Place.reg_shift :
    W.Reg (v.shift t A) X ↔ W.Reg A X :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

@[wt] theorem Visible.shift (h : W.Visible A X) :
    W.Visible (v.shift t A) X :=
  (v.isLine t).visible h

theorem Place.visible_shift :
    W.Visible (v.shift t A) X ↔ W.Visible A X :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

@[wt] theorem Rational.shift (h : W.Rational A B g) :
    W.Rational (v.shift t A) (v.shift t B) g :=
  (v.isLine t).rational h

theorem Place.rational_shift :
    W.Rational (v.shift t A) (v.shift t B) g ↔ W.Rational A B g :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

@[wt] theorem Comm.shift (h : W.Comm A B) :
    W.Comm (v.shift t A) (v.shift t B) :=
  (v.isLine t).comm h

theorem Place.comm_shift :
    W.Comm (v.shift t A) (v.shift t B) ↔ W.Comm A B :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

@[wt] theorem Saturated.shift (h : W.Saturated A U) :
    W.Saturated (v.shift t A) (v.shiftCut t U) where
  le := v.shiftCut_le_full t h.le
  bundle := by rw [← v.shift_quot t h.le, v.bundle_shift]; exact h.bundle

namespace Place

theorem saturated_shift :
    W.Saturated (v.shift t A) (v.shiftCut t U) ↔ W.Saturated A U :=
  ⟨fun h => by simpa using h.shift v (-t), fun h => h.shift v t⟩

theorem sat_shift (x : W.Reg A X) :
    W.sat (v.shift t A) X = v.shiftCut t (W.sat A X) :=
  (v.isLine t).sat_mul x

theorem pre_shift (x : W.Reg A X) :
    W.pre (v.shift t A) X = v.shift t (W.pre A X) :=
  (v.isLine t).pre_mul x

theorem post_shift (x : W.Reg A X) :
    W.post (v.shift t A) X = v.shift t (W.post A X) :=
  (v.isLine t).post_mul x

theorem inc_shift (x : W.Reg A X) :
    W.inc (v.shift t A) X = v.shiftArr t (W.inc A X) :=
  (v.isLine t).inc_mul x

theorem proj_shift (x : W.Reg A X) :
    W.proj (v.shift t A) X = v.shiftArr t (W.proj A X) :=
  (v.isLine t).proj_mul x

theorem deg_shift (x : W.Reg A X) :
    W.deg (v.shift t A) X = W.deg A X + v.weight * t * len X := by
  rw [shift, (v.isLine t).deg_mul x, v.d_line]

theorem pole_shift (h : W.Rational A B g) :
    W.pole (v.shift t A) (v.shift t B) g = W.pole A B g :=
  (v.isLine t).pole_mul h

theorem domain_shift (h : W.Rational A B g) :
    W.domain (v.shift t A) (v.shift t B) g = v.shift t (W.domain A B g) :=
  (v.isLine t).domain_mul h

theorem formGap_shift (h : W.Comm A B) :
    W.formGap (v.shift t A) (v.shift t B) = W.formGap A B :=
  (v.isLine t).formGap_mul h

theorem band_shift (A B) :
    W.band (v.shift t A) (v.shift t B) = v.shift t (W.band A B) := by
  rwₒ [band, band, incl_shift, shift_quot, shiftCut_im]

theorem bandProj_shift (A B) :
    W.bandProj (v.shift t A) (v.shift t B) = v.shiftArr t (W.bandProj A B) := by
  rwₒ [bandProj, bandProj, incl_shift, shiftArr_proj, shiftCut_im]

theorem bandCut_shift (A B C) :
    W.bandCut (v.shift t A) (v.shift t B) (v.shift t C) =
      v.shiftCut t (W.bandCut A B C) := by
  rw [bandCut, bandCut, bandProj_shift, incl_shift, shiftCut_map, shiftCut_im]

theorem bandForm_shift (A B U) :
    W.bandForm (v.shift t A) (v.shift t B) (v.shiftCut t U) =
      v.shift t (W.bandForm A B U) := by
  have : (W.bandProj A B).src = B := Ob.src_proj ..
  rwₒ [bandForm, bandForm, bandProj_shift, shift_sub, shiftCut_comap]

end Place
end OAI.NumberTheory.BSD.RADCOM.Coh
