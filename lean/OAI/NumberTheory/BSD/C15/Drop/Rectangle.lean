module

public import OAI.NumberTheory.BSD.C15.Drop.Push
public import OAI.NumberTheory.BSD.C15.Mixed.Transfer
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Rectangle test for comparison pushes

Push sends rectangle at depths i,j into cross at depths r,s, if
`r+s < i+j+e`. Here e is the difference-test width.

Indeed, the rectangle is an image of a product multiplier. On this
image, the comparison factors through a difference depth e followed
by the product multiplier. But at that shape (wide minus rectangle
depths), the difference depth e is inside the sum of axis depths
r-i and s-j. This is triangle; the width inequalities ensure PD.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.Mixed.Trade

open ShaFiniteness Stage Obj Horiz FMat


variable {X : Case} {S : ArithSys} (T : Trade X) (F : Bank X S)
  [MulAPI] [TorsAPI] [TriangleAPI] {i j : ℚ}

private lemma residual (hi : i < T.v₁) (hj : j < T.v₂)
    {a b : ℚ} (h : a+b ≤ T.e) :
    F.depth (T.Qw.dec (T.xyw i j)) T.dz T.e ≤
      F.depth (T.Qw.dec (T.xyw i j)) T.xv a ⊔
      F.depth (T.Qw.dec (T.xyw i j)) T.yv b := by
  rcases lt_or_ge a 0 with ha|ha
  · rw [F.depth_neg ha, top_sup_eq]; exact le_top
  rcases lt_or_ge b 0 with hb|hb
  · rw [F.depth_neg hb, sup_top_eq]; exact le_top
  have hs := (T.step_xy T.w₁ T.w₂ i j).left
  refine (F.depth_anti hs T.wd h).trans ?_
  have pd : ((T.Qw.dec (T.xyw i j)).dec (T.xyw a b)).Good := by
    rw [Shape.dec_dec, T.xyw_add]
    apply T.good_dec
    · cash only [h, hi, hb, T.add_lt₁]
    · cash only [h, hj, ha, T.add_lt₂]
  have hz : (1 : ℤ) • T.xv + (-1 : ℤ) • T.yv = T.dz := by
    rw [one_smul, neg_smul, one_smul, ← sub_eq_add_neg]
  have tri := TriangleAPI.j_triangle F hs T.wx T.wy 0 0
    (hz.trans_ne T.wd.ne) ha hb pd
  rw [hz, smul_zero, smul_zero, add_zero] at tri
  exact tri


variable [SplitAPI] [OKAPI]

lemma push_rectangle
    {f : T.Arrow F} (hf : F.Preserves T.Qv T.Qd f.fiber)
    {r s : ℚ} (hi : 0 ≤ i) (hi' : i < T.v₁) (hj : 0 ≤ j) (hj' : j < T.v₂)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r+s < i+j+T.e) :
    (T.push F f).map (F.depth (T.xL T.v₁) T.xv i ⊗ₛ F.depth (T.yL T.v₂) T.yv j) ≤
      (F.depth (T.xL T.w₁) T.xv r).cross (F.depth (T.yL T.w₂) T.yv s) := by
  have ox := ok_tors X.E T.wx.row (0 : Dyad).isOfFinAddOrder hi
  have oy := ok_tors X.E T.wy.row (0 : Dyad).isOfFinAddOrder hj
  rw [← F.map_split_depth_cross (T.join ..) (T.xwall _) (T.ywall _) hr hs,
    F.depth_eq hi, F.depth_eq hj,
    ← F.map_split_mul_pair (T.join ..) ((T.ux _).sq i) ((T.uy _).sq j) ox oy]
  refine (T.push_range F hf (T.xyw_ok i j) (ox.mul oy)).trans ?_
  have hr' : (r-i) + (s-j) ≤ T.e := by cash only [h]
  refine (T.sw F).fiber.hom.map_mono
    (((F.mul ..).map_mono (T.residual F hi' hj' hr')).trans ?_)
  rw [Hom.map_sup]
  have st := T.step_xy T.w₁ T.w₂ i j
  refine sup_le_sup ?_ ?_
  · simpa only [sub_add_cancel] using F.map_depth_mul_pair st T.wx hi oy (r-i)
  · have st' : (T.Qw.dec (T.xyw i j)).Step T.Qw (T.yw j + T.xw i) := by
      rw [add_comm]; exact st
    rw [mul_comm]
    simpa only [sub_add_cancel] using F.map_depth_mul_pair st' T.wy hj ox (s-j)

end OAI.NumberTheory.BSD.Mixed.Trade
