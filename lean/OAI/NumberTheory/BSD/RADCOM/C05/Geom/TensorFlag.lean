module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.CylinderFlag
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.RectAPI

/-!
# External product flags in a sheet
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]
variable (X Y : C.Ob)

/-- Rectangle on cuts of a pair of objects. -/
def rectCut (U : Set.Iic X.full) (V : Set.Iic Y.full) : Set.Iic (X * Y).full :=
  ⟨U.1 * V.1, Cut.mul_le_full U.2 V.2⟩

theorem lFlag_eq_push : X.lFlag Y = pushF (X.rectCut Y · ⊤) :=
  (X.via_lFlag Y).function_eq

theorem rFlag_eq_push : X.rFlag Y = pushF (X.rectCut Y ⊤) :=
  (X.via_rFlag Y).function_eq

theorem tensorFlag_eq : X.tensorFlag Y = rectF (X.rectCut Y) := by
  funext x y
  rw [tensorFlag, rectF, lFlag_eq_push, rFlag_eq_push]

theorem tensorFlag_shift (x : X.Flag) (y : Y.Flag) (a b : ℝ) :
    X.tensorFlag Y (shift x a) (shift y b) = shift (X.tensorFlag Y x y) (a + b) := by
  rw [tensorFlag, (X.via_lFlag Y).map_shift, (X.via_rFlag Y).map_shift, cadd_shift, tensorFlag]

theorem tensorFlag_mono {x x' : X.Flag} {y y' : Y.Flag} (h : x ≤ x') (k : y ≤ y') :
    X.tensorFlag Y x y ≤ X.tensorFlag Y x' y' :=
  cadd_mono ((X.via_lFlag Y).map_mono h) ((X.via_rFlag Y).map_mono k)

theorem continuous_tensorFlag : Continuous (Function.uncurry (X.tensorFlag Y)) :=
  Continuous.cadd ((X.via_lFlag Y).continuous_map.comp continuous_fst)
    ((X.via_rFlag Y).continuous_map.comp continuous_snd)

variable [C.PureRects]

theorem isRect : IsRect (X.rectCut Y) where
  top := Subtype.ext (full_mul ..).symm
  inf u v x y := Subtype.ext (Cut.mul_inf_mul_cut u.2 v.2 x.2 y.2).symm
  len u v := Cut.len_mul u.2 v.2


theorem pair_cylinders (x : X.Flag) (y : Y.Flag) :
    pair (X.lFlag Y x) (X.rFlag Y y) = len x * len y := by
  simp only [lFlag_eq_push, rFlag_eq_push]
  exact (X.isRect Y).pair_push_push ..


theorem rotates_left (x x' : X.Flag) (y : Y.Flag) :
    Rotates (X.lFlag Y x) (X.lFlag Y x') (X.rFlag Y y) := by
  simp only [lFlag_eq_push, rFlag_eq_push]
  exact (X.isRect Y).rotates_left ..


theorem rotates_right (y y' : Y.Flag) (x : X.Flag) :
    Rotates (X.rFlag Y y) (X.rFlag Y y') (X.lFlag Y x) := by
  simp only [lFlag_eq_push, rFlag_eq_push]
  exact (X.isRect Y).rotates_right ..


theorem rotates_tensorFlag (x x' : X.Flag) (y y' : Y.Flag) :
    Rotates (X.tensorFlag Y x y) (X.lFlag Y x') (X.rFlag Y y') := by
  simp only [lFlag_eq_push, rFlag_eq_push, tensorFlag_eq]
  exact (X.isRect Y).rotates_rectF ..


theorem tensorFlag_cadd (x x' : X.Flag) (y y' : Y.Flag) :
    X.tensorFlag Y (cadd x x') (cadd y y') =
      cadd (X.tensorFlag Y x y) (X.tensorFlag Y x' y') := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).rectF_cadd ..


theorem pair_tensorFlag (x x' : X.Flag) (y y' : Y.Flag) :
    pair (X.tensorFlag Y x y) (X.tensorFlag Y x' y') =
      Y.rk * pair x x' + X.rk * pair y y' + len x * len y' + len x' * len y := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).pair_rectF ..


theorem len_tensorFlag (x : X.Flag) (y : Y.Flag) :
    len (X.tensorFlag Y x y) = Y.rk * len x + X.rk * len y := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).len_rectF ..


theorem dil_tensorFlag (t : ℝ) (x : X.Flag) (y : Y.Flag) :
    dil t (X.tensorFlag Y x y) = X.tensorFlag Y (dil t x) (dil t y) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).dil_rectF ..


theorem chord_tensorFlag (x x' : X.Flag) (y y' : Y.Flag) (t : unitInterval) :
    chord (X.tensorFlag Y x y) (X.tensorFlag Y x' y') t =
      X.tensorFlag Y (chord x x' t) (chord y y' t) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).chord_rectF ..


theorem size_tensorFlag_sq (x : X.Flag) (y : Y.Flag) :
    size (X.tensorFlag Y x y) ^ 2 =
      Y.rk * size x ^ 2 + X.rk * size y ^ 2 + 2 * (len x * len y) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).size_rectF_sq ..


theorem dist_tensorFlag_sq (x x' : X.Flag) (y y' : Y.Flag) :
    dist (X.tensorFlag Y x y) (X.tensorFlag Y x' y') ^ 2 =
      Y.rk * dist x x' ^ 2 + X.rk * dist y y' ^ 2 +
        2 * ((len x - len x') * (len y - len y')) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).dist_rectF_sq ..


theorem displ_tensorFlag (x x' : X.Flag) (y y' : Y.Flag) :
    displ (X.tensorFlag Y x y) (X.tensorFlag Y x' y') = (displ x x').conv (displ y y') := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).displ_rectF ..


theorem marginal_tensorFlag (x : X.Flag) (y : Y.Flag) :
    displ 0 (X.tensorFlag Y x y) = (displ 0 x).conv (displ 0 y) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).marginal_rectF ..


end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
