module

public import OAI.NumberTheory.BSD.Cat.Grid.DegDefs

/-!
# Slicing a product-grid rule

`R.slice a x b y`: rectangle law on slicing both inputs. Target interval
runs from the corresponding corner to the high box. Cylinders and crosses
are corners. A box is the sup of an unsliced box with the corner.

`Grid.slice`: degree product-grid rule on slicing. The key three-box step
is `d_box_add_corner`; it uses split additivity and the formulas for corners.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Set

namespace OAI.NumberTheory.BSD.Rect

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  (R : Rect L M P)
  {a x u : L} {b y v : M}

/-- Vary the lower endpoints inside a pair of intervals. -/
theorem corners_inf (hau : a ≤ u) (hux : u ≤ x) (hbv : b ≤ v) (hvy : v ≤ y) :
    R.corner u x b y ⊓ R.corner a x v y = R.corner a x b y ⊔ R.box u v := by
  have h : R.cross u b ⊓ R.cross a v = R.cross a b ⊔ R.box u v := by
    rw [cross_sup_box, sup_eq_right.mpr hau, sup_eq_right.mpr hbv]
  rw [R.corner_eq_inf hux (hbv.trans hvy), R.corner_eq_inf (hau.trans hux) hvy,
    inf_inf_inf_comm, inf_idem, h, R.corner_eq_inf (hau.trans hux) (hbv.trans hvy),
    inf_sup_assoc_of_le _ (R.box_mono hux hvy)]

theorem corners_sup (x y) (hau : a ≤ u) (hbv : b ≤ v) :
    R.corner u x b y ⊔ R.corner a x v y = R.corner u x v y := by
  simp only [corner]
  rw [sup_sup_sup_comm, sup_eq_left.mpr (R.box_mono hau le_rfl),
    sup_eq_right.mpr (R.box_mono le_rfl hbv)]

theorem box_inf_corner (hau : a ≤ u) (hux : u ≤ x) (hbv : b ≤ v) (hvy : v ≤ y) :
    R.box u v ⊓ R.corner a x b y = R.corner a u b v := by
  rw [R.corner_eq_inf (hau.trans hux) (hbv.trans hvy), ← inf_assoc,
    inf_eq_left.mpr (R.box_mono hux hvy), ← R.corner_eq_inf hau hbv]

section
variable (a x b y) [h1 : Fact (a ≤ x)] [h2 : Fact (b ≤ y)]

/-- Sliced rectangle law. -/
def slice :
    Rect (Icc a x) (Icc b y) (Icc (R.corner a x b y) (R.box x y)) where
  left := {
    toFun u := ⟨R.corner u x b y,
      R.corner_mono u.2.1 le_rfl le_rfl le_rfl, R.corner_le_box u.2.2 h2.out⟩
    map_bot' := rfl
    map_top' := Subtype.ext (sup_eq_left.mpr (R.box_mono le_rfl h2.out))
    map_inf' u v := Subtype.ext (show
        R.corner (u.val ⊓ v.val) x b y = R.corner u x b y ⊓ R.corner v x b y by
      rw [R.corner_eq_inf (inf_le_of_left_le u.2.2) h2.out,
        R.corner_eq_inf u.2.2 h2.out, R.corner_eq_inf v.2.2 h2.out,
        inf_inf_inf_comm (R.box ..) (R.cross u b), inf_idem, cross_inf_left])
    map_sup' u v := Subtype.ext (show
        R.corner (u.val ⊔ v.val) x b y = R.corner u x b y ⊔ R.corner v x b y by
      simp only [corner]
      rw [sup_sup_sup_comm (R.box u y), sup_idem, box_sup_left])
  }
  right := {
    toFun v := ⟨R.corner a x v y,
      R.corner_mono le_rfl le_rfl v.2.1 le_rfl, R.corner_le_box h1.out v.2.2⟩
    map_bot' := rfl
    map_top' := Subtype.ext (sup_eq_right.mpr (R.box_mono h1.out le_rfl))
    map_inf' u v := Subtype.ext (show
        R.corner a x (u.val ⊓ v.val) y = R.corner a x u y ⊓ R.corner a x v y by
      rw [R.corner_eq_inf h1.out (inf_le_of_left_le u.2.2),
        R.corner_eq_inf h1.out u.2.2, R.corner_eq_inf h1.out v.2.2,
        inf_inf_inf_comm (R.box ..) (R.cross a u), inf_idem, cross_inf_right])
    map_sup' u v := Subtype.ext (show
        R.corner a x (u.val ⊔ v.val) y = R.corner a x u y ⊔ R.corner a x v y by
      simp only [corner]
      rw [sup_sup_sup_comm (R.box a y), sup_idem, box_sup_right])
  }
  box u v := ⟨R.corner a x b y ⊔ R.box u v, le_sup_left,
    sup_le (R.corner_le_box h1.out h2.out) (R.box_mono u.2.2 v.2.2)⟩
  box_eq_inf u v := Subtype.ext (R.corners_inf u.2.1 u.2.2 v.2.1 v.2.2).symm
  len_box u v := by
    change len (R.corner a x b y ⊔ R.box u v) - len (R.corner a x b y) =
      (len u.val - len a) * (len v.val - len b)
    rw [sup_comm, ← gap_eq_sup, gap_eq, R.box_inf_corner u.2.1 u.2.2 v.2.1 v.2.2,
      R.len_box_sub_corner u.2.1 v.2.1]
  len_bot_left := HeckeWeil.AR.len_bot
  len_bot_right := HeckeWeil.AR.len_bot

variable {a x b y}

@[simp] theorem slice_left (u : Icc a x) :
    ((R.slice a x b y).left u).val = R.corner u x b y := rfl

@[simp] theorem slice_right (v : Icc b y) :
    ((R.slice a x b y).right v).val = R.corner a x v y := rfl

@[simp] theorem slice_box (u : Icc a x) (v : Icc b y) :
    ((R.slice a x b y).box u v).val = R.corner a x b y ⊔ R.box u v := rfl

@[simp] theorem slice_cross (u : Icc a x) (v : Icc b y) :
    ((R.slice a x b y).cross u v).val = R.corner u x v y :=
  R.corners_sup x y u.2.1 v.2.1

end

namespace Grid

variable {R} {D : Degree L} {E : Degree M} {F : Degree P}
  (g : R.Grid D E F)

include g

/-- Three-box formula. -/
theorem d_box_add_corner (hau : a ≤ u) (hux : u ≤ x) (hbv : b ≤ v) (hvy : v ≤ y)
    (ha : D.reg a) (hu : D.reg u) (hx : D.reg x)
    (hb : E.reg b) (hv : E.reg v) (hy : E.reg y) :
    F.d (R.corner a x b y ⊔ R.box u v) - F.d (R.corner a x b y) =
      F.d (R.box u v) - F.d (R.corner a u b v) := by
  have h : R.corner a x b y ⊔ R.box u v = R.box a y ⊔ R.corner u x b v := by
    simp only [corner]; ac_rfl
  have hvhi : R.corner u x b v ≤ R.right v :=
    (R.corner_le_box hux hbv).trans (R.box_le_right ..)
  have hvlo : R.box a v ≤ R.corner u x b v :=
    (R.box_mono hau le_rfl).trans le_sup_left
  rw [h, g.d_split ha hv (g.reg_box ha hy) (g.reg_corner hu hx hb hv)
      (R.box_mono le_rfl hvy) (R.box_le_left ..) hvlo hvhi,
    g.d_corner hux hbv hu hx hb hv,
    g.d_corner (hau.trans hux) (hbv.trans hvy) ha hx hb hy,
    g.d_corner hau hbv ha hu hb hv]
  ring

variable [h1 : Fact (a ≤ x)] [h2 : Fact (b ≤ y)]

theorem slice (ha : D.reg a) (hx : D.reg x) (hb : E.reg b) (hy : E.reg y) :
    (R.slice a x b y).Grid (D.interval ha hx) (E.interval hb hy)
      (F.interval (g.reg_corner ha hx hb hy) (g.reg_box hx hy)) := by
  let S := R.slice a x b y
  have bx : ∀ {u : Icc a x} {v : Icc b y}, D.reg u → E.reg v → F.reg (S.box u v) :=
    fun hu hv => F.reg_sup (g.reg_corner ha hx hb hy) (g.reg_box hu hv)
  refine ⟨bx, ?_, ?_⟩
  · intro u v hu hv
    change D.reg u at hu
    change E.reg v at hv
    rw [F.d_interval (bx hu hv), D.d_interval hu, E.d_interval hv,
      slice_box, ShaFiniteness.len_Icc, ShaFiniteness.len_Icc,
      g.d_box_add_corner u.2.1 u.2.2 v.2.1 v.2.2 ha hu hx hb hv hy,
      g.d_box_sub_corner u.2.1 v.2.1 ha hu hb hv]
  · intro u v hu hv
    change D.reg u at hu
    change E.reg v at hv
    have hl : F.reg (S.left u) := g.reg_corner hu hx hb hy
    have hr : F.reg (S.right v) := g.reg_corner ha hx hv hy
    have hc : F.reg (S.cross u v) := F.reg_sup hl hr
    rw [F.d_interval hc, F.d_interval hl, F.d_interval hr, F.d_interval (bx hu hv)]
    dsimp only [S]
    rw [slice_cross, slice_left, slice_right, slice_box,
      g.d_box_add_corner u.2.1 u.2.2 v.2.1 v.2.2 ha hu hx hb hv hy,
      g.d_corner u.2.2 v.2.2 hu hx hv hy,
      g.d_corner u.2.2 h2.out hu hx hb hy,
      g.d_corner h1.out v.2.2 ha hx hv hy,
      g.d_corner h1.out h2.out ha hx hb hy,
      g.d_corner u.2.1 v.2.1 ha hu hb hv]
    ring

end Grid
end OAI.NumberTheory.BSD.Rect
