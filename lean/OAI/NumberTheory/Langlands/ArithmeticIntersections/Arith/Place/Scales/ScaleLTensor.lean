module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LTensor
public import OAI.CategoryTheory.Langlands.FBZoom.ZoomTensor

/-! # Tensoring scaled local arrows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales

open CategoryTheory.Langlands
open scoped Ac

variable {R : Arith} {c d : {x : ℝ // 0 < x}}
  {v : Place R} {w : Place (R.scale c)} (h : v.Scales w d)
  {a b a' b' : ℝ}

open FBZoom

/-- Scaled comparison typed in the unscaled category. -/
@[instance_reducible] def scaledTailMul (a' : ℝ) (X Y : R.C) :
    IsoA (C := R.C)
      (@tObj R.C _ (w.tail a' X) (w.tail a' Y)) (w.tail a' (@tObj R.C _ X Y)) :=
  w.tailMul a' X Y

set_option backward.isDefEq.respectTransparency.types false in
theorem tailId_mul (ha : d * a = a') (X Y : R.C) :
    (v.tailMul a X Y).inv ≫ₐ (h.tailId ha X).hom ⊗ₐ (h.tailId ha Y).hom =
    (h.tailId ha (X ⊗ₒ Y)).hom ≫ₐ (scaledTailMul (w:=w) a' X Y).inv := by
  apply (v.cutTail_epic a (X ⊗ₒ Y)).cancel.mp
  rw [← Mor.seq_assoc,v.cut_tailMul_inv,tMap_seq_tMap,← Mor.seq_assoc,
    h.cut_tailId,h.cut_tailId,h.cut_tailId]
  exact (w.cut_tailMul_inv ..).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem tailId_carry (ha : d*a=a') {X X' : R.C} (f : Mor (v.tail a X) (v.tail a X')) :
    (h.tailId ha X).hom ≫ₐ h.carry ha ha f = f ≫ₐ (h.tailId ha X').hom := by
  simp [carry]

set_option backward.isDefEq.respectTransparency.types false in
theorem carry_mul (ha : d*a=a') {X X' Y Y' : R.C}
    (f : Mor (v.tail a X) (v.tail a X')) (g : Mor (v.tail a Y) (v.tail a Y')) :
    h.carry ha ha ((v.tailMul a X Y).inv ≫ₐ f ⊗ₐ g ≫ₐ (v.tailMul a X' Y').hom) =
    (scaledTailMul (w:=w) a' X Y).inv ≫ₐ h.carry ha ha f ⊗ₐ h.carry ha ha g ≫ₐ
      (scaledTailMul (w:=w) a' X' Y').hom := by
  apply (h.tailId ha (X ⊗ₒ Y)).hom_isIso.cancel_left.mp
  apply (scaledTailMul (w:=w) a' X' Y').inv_isIso.cancel_right.mp
  rw [h.tailId_carry]
  simp only [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  rw [← h.tailId_mul, IsoA.hom_inv_seq,
    ← Mor.seq_assoc (h.tailId ha _).hom, ← h.tailId_mul, Mor.seq_assoc, tMap_seq_tMap,
    tMap_seq_tMap, h.tailId_carry, h.tailId_carry]

variable [v.Central] [w.Central] [SlopeTensor R] [SlopeTensor (R.scale c)]
variable {A A' B B' : R.Bundle}

private abbrev mi (v : Place R) [v.Central] (A B : R.Bundle) :
    MulId (v.formal A) (v.formal B) (v.formal (A.tensor B)) :=
  v.formalMul A.obj B.obj

private theorem formalScale_tensor
    (f : Mor (v.formal A) (v.formal A')) (g : Mor (v.formal B) (v.formal B')) :
    h.formalScale (mulI (mi v A B) (mi v A' B') f g) =
    mulI (mi w (A.scale c) (B.scale c)) (mi w (A'.scale c) (B'.scale c))
      (h.formalScale f) (h.formalScale g) :=
  FB.ext fun t => h.carry_mul (div_eqn d t) (v.readTail _ f) (v.readTail _ g)

omit [w.Central] [SlopeTensor (R.scale c)] in
private theorem toBF_tensor (f : v.Lhom A A') (g : v.Lhom B B') :
    v.toBF (A := A.tensor B) (B := A'.tensor B') (f ⊗ₐ g) =
      mulB (mi v A B) (mi v A' B') (v.toBF f) (v.toBF g) :=
  bounded_tensor f g

theorem lMap_tensor (f : v.Lhom A A') (g : v.Lhom B B') :
    h.lMap (A := A.tensor B) (B := A'.tensor B') (f ⊗ₐ g) =
      h.lMap f ⊗ₐ h.lMap g := by
  suffices h.zoom.Maps (A.tensor B) (A'.tensor B')
      (fun _ => v.toBF (A := A.tensor B) (B := A'.tensor B') (f ⊗ₐ g))
      (w.toBF (A := (A.scale c).tensor (B.scale c)) (B := (A'.scale c).tensor (B'.scale c))
        (h.lMap f ⊗ₐ h.lMap g)) from
    (h.lMap_maps (A := A.tensor B) (B := A'.tensor B') (f ⊗ₐ g)).unique this
  simp only [toBF_tensor]
  exact FBZoom.Maps.tensor (z := h.zoom)
    (a := A) (a' := A') (b := B) (b' := B') (c := A.tensor B) (c' := A'.tensor B')
    (fun _ => mi v A B) (mi w _ _) (fun _ => mi v A' B') (mi w _ _)
    (fun p q => h.formalScale_tensor (p ()) (q ()))
    (fun p q => h.formalScale_tensor (p ()) (q ()))
    (h.lMap_maps f) (h.lMap_maps g)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales
