module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Partition
public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Wall

/-! PP calculations for scalar walls. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open _root_.MeasureTheory Filter Set Topology TimeGroup

open ArithmeticIntersections Tower
open scoped Ac
variable {B : Base} [B.Valid] [B.R.NeutralTensor]
  {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  {J : Type} [Finite J] {y i : J}

/-- Colength of a pair of walls in a line of readings. -/
def priceTag (A : T.Atlas) [A.Valid] (y i : J) (p : ℝ → WinRead (T.prod J))
    (w : NNReal) (P Q : Scalar) :=
  pairCost p (wall A i w P) (wall A y w Q)

variable [LevelSourceAPI]
  (A : T.Atlas) [A.Valid] [A.Unit]
  {p : ℝ → WinRead (T.prod J)} (h : Heads p)
  (j : J) {w u : NNReal} {P Q : Scalar}

include h

lemma wall_size (hp : P.mass ≤ w) {d} (hd : 0 ≤ d) :
    col ((p d).sp (wall A j w P)) = d * P.mass := by
  rw [← col_wall A j hp, col, col, ← (h.good d).sp_top,
      (h.good d).rk_sp, (h.good d).rk_sp, max_eq_left hd, mul_sub]

lemma wall_head (hp : P.mass ≤ w) {d t} (hd : 0 ≤ d) (ht : d ≤ t) :
    col ((p t).sp (wall A j w P) ⊔ (p t).mark d _) = d * P.mass := by
  have e := h.head (wall A j w P) (wall A j w P) hd ht
  simp only [pairCost, sup_idem] at e
  rw [← e, wall_size A h j hp hd]

lemma tag_ub (hp : P.mass ≤ w) (hq : Q.mass ≤ w) {d} (hd : 0 ≤ d) :
    priceTag A y i p w P Q d ≤ d * min P.mass Q.mass := by
  rw [(monotone_mul_left_of_nonneg hd).map_min, ← wall_size A h i hp hd,
    ← wall_size A h y hq hd]
  exact le_min (col_anti le_sup_left) (col_anti le_sup_right)

lemma tag_lip (P Q P' Q' : Scalar) {d} (hd : 0 ≤ d) :
    |priceTag A y i p w P Q d - priceTag A y i p w P' Q' d| ≤
      d * (dist P P' + dist Q Q') := by
  have Bnd (k : J) (U V : Scalar) :
      rdist ((p d).sp (wall A k w U)) ((p d).sp (wall A k w V)) ≤ d * dist U V := by
    rw [← dist_eq_rdist]
    apply ((h.good d).dist_sp _ _).trans
    rw [max_eq_left hd]
    exact mul_le_mul_of_nonneg_left (dist_wall ..) hd
  unfold priceTag pairCost col
  rw [sub_sub_sub_cancel_left, abs_sub_comm, mul_add]
  exact (abs_rk_sub_le_rdist ..).trans
    (((le_add_of_nonneg_right (rdist_nonneg ..)).trans
      (rdist_sup_add_rdist_inf ..)).trans (add_le_add (Bnd ..) (Bnd ..)))

variable [T.ProductLaws]
  (lights : ∀ d, (p d).Lights (T.const y)) (hi : i ≠ y)
include lights hi

lemma tag_width (hp : P.mass ≤ w) (hu : w ≤ u)
    {d t} (hd : 0 ≤ d) (ht : d ≤ t)
    (whole : priceTag A y i p w P Q t = priceTag A y i p u P Q t) :
    priceTag A y i p w P Q d = priceTag A y i p u P Q d := by
  rw [priceTag, priceTag, h.head _ _ hd ht, h.head _ _ hd ht]
  let f := A.rad (Classical.ofNonempty) w.property u.property
  apply col_width f (x := (p t).sp (wall A i w P)) (x' := (p t).sp (wall A i u P))
    _ le_sup_left le_sup_left _ ((p t).mark d |>.stable f) _ whole
  · rw [wall_head A h i hp hd ht, wall_head A h i (hp.trans hu) hd ht]
  · rw [← (lights t).sp_pre f (wall_const A hi), wall_rad A i hu]
  · have carry (k : J) (U : Scalar) :
        (p t).map f ((p t).sp (wall A k w U)) ≤ (p t).sp (wall A k u U) := by
      apply (h.good t).inc
      rw [(T.prod J).gc f, wall_rad A k hu]
    rw [((p t).gc f).l_sup]
    exact sup_le_sup (carry ..) (carry ..)
  · rw [wall_size A h i hp (hd.trans ht), wall_size A h i (hp.trans hu) (hd.trans ht)]

lemma tag_split (hp : P.mass ≤ w) {s : Set ℝ} (hs : MeasurableSet s)
    {d t} (hd : 0 ≤ d) (ht : d ≤ t)
    (whole : priceTag A y i p w P Q t =
      priceTag A y i p w (mask P hs) (mask Q hs) t +
      priceTag A y i p w (mask P hs.compl) (mask Q hs.compl) t) :
    priceTag A y i p w P Q d =
      priceTag A y i p w (mask P hs) (mask Q hs) d +
      priceTag A y i p w (mask P hs.compl) (mask Q hs.compl) d := by
  have maskLe (k : J) (U : Scalar) {s} (hs : MeasurableSet s) :
      (p t).sp (wall A k w U) ≤ (p t).sp (wall A k w (mask U hs)) :=
    (h.good t).obs.mono (wall_anti A k (mask_le U hs))
  simp only [priceTag, h.head _ _ hd ht]
  refine col_split (maskLe i P hs) (maskLe i P hs.compl) ?_
    (sup_le_sup (maskLe ..) (maskLe ..)) (sup_le_sup (maskLe ..) (maskLe ..))
    le_sup_left le_sup_left le_sup_left whole ?_
  · rw [← (lights t).sp_sup (wall_const A hi) (wall_const A hi),
      wall_mask A i hp, (h.good t).sp_top]
  · have small {s} (hs : MeasurableSet s) :=
      (Profile.mass_le_mass (mask_le P hs)).trans hp
    rw [wall_head A h i hp hd ht, wall_head A h i (small hs) hd ht,
        wall_head A h i (small hs.compl) hd ht, mask_add P hs, mul_add]

end OAI.NumberTheory.Langlands.FundamentalCurve.Band
