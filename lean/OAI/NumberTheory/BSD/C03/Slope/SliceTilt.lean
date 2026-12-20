module
public import OAI.NumberTheory.BSD.C03.Slope.Tilt
public import OAI.NumberTheory.BSD.Cat.Grid.Slice
public import OAI.NumberTheory.BSD.Prob.Crop.Basic

/-!
# Tilted slopes on slices

`IsCell`: the small rectangle realizes a slice of the large one,
including the three degrees by restriction.

Push penalties on the small rectangle's factors to the large one's.
Then we still have a slice for the penalized degrees (with
corresponding cylindrical penalties on the outputs). Indeed, on
the output interval, the penalty associated to a cylinder restricts
up to a constant to a penalty by the *clipped* cylinder.

Thus if for all penalties the large rectangle has convolution of
slope laws on cells, the small rectangle satisfies tilted
compatibility. For full cells, this is simply transport along
isomorphisms (no need for convolution on cells).
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Rect
open Penalty

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
variable {L' M' P' : Type*} [RankLat L'] [RankLat M'] [RankLat P']

/-- Slice identification, small to large, including degree data. -/
structure IsCell
    (R : Rect L M P) (D : Degree L) (E : Degree M) (F : Degree P)
    (R' : Rect L' M' P') (D' : Degree L') (E' : Degree M') (F' : Degree P')
    (i : L → L') (j : M → M') (k : P → P') : Prop where
  left : D'.Crops i D 0
  right : E'.Crops j E 0
  out : F'.Crops k F 0
  bot : k ⊥ = R'.corner (i ⊥) (i ⊤) (j ⊥) (j ⊤)
  box x y : k (R.box x y) = k ⊥ ⊔ R'.box (i x) (j y)

variable {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}
variable {R' : Rect L' M' P'} {D' : Degree L'} {E' : Degree M'} {F' : Degree P'}
variable {i : L → L'} {j : M → M'} {k : P → P'}

namespace IsCell
variable (c : R.IsCell D E F R' D' E' F' i j k)
include c

theorem swap : R.swap.IsCell E D F R'.swap E' D' F' j i k where
  left := c.right
  right := c.left
  out := c.out
  bot := c.bot.trans (swap_corner ..).symm
  box y x := c.box x y

theorem top : k ⊤ = R'.box (i ⊤) (j ⊤) := by
  rw [show (⊤ : P) = R.box ⊤ ⊤ by simp, c.box, c.bot]
  exact sup_eq_right.mpr (R'.corner_le_box (c.left.lo _) (c.right.lo _))

theorem left_cyl (x) :
    k (R.left x) = k ⊥ ⊔ (R'.left (i x) ⊓ k ⊤) := by
  rw [← box_top_right, c.box, c.top, left_inf_box,
    inf_eq_left.mpr (c.left.hi x)]

theorem right_cyl (y) :
    k (R.right y) = k ⊥ ⊔ (R'.right (j y) ⊓ k ⊤) :=
  c.swap.left_cyl y

omit c in
private theorem gap_clip {a b x : P} (ha : a ≤ x) (hb : x ≤ b) (w : P) :
    gap x w - gap a w = gap x (a ⊔ (w ⊓ b)) := by
  have cut (z) (hz : z ≤ b) : gap z w = gap z (w ⊓ b) := by
    rw [gap_eq, gap_eq, inf_comm w b, ← inf_assoc, inf_eq_left.mpr hz]
  rw [cut x hb, cut a (ha.trans hb), gap_eq_sup, gap_eq_sup,
    sub_sub_sub_cancel_right, gap_eq_sup, ← sup_assoc, sup_eq_left.mpr ha]

theorem gap_left (x z) :
    gap (k z) (R'.left (i x)) - gap (k ⊥) (R'.left (i x)) = gap z (R.left x) := by
  rw [gap_clip (c.out.lo z) (c.out.hi z), ← c.left_cyl, c.out.toFolio.gap_eq]

theorem gap_right (y z) :
    gap (k z) (R'.right (j y)) - gap (k ⊥) (R'.right (j y)) = gap z (R.right y) :=
  c.swap.gap_left y z

theorem cost (p : Penalty L) (q : Penalty M) (z : P) :
    (R'.penalty (p.push i) (q.push j)).cost (k z) -
      (R'.penalty (p.push i) (q.push j)).cost (k ⊥) =
    (R.penalty p q).cost z := by
  simp only [penalty, add_cost, push_push, push_cost]
  rw [add_sub_add_comm, ← sum_sub, ← sum_sub]
  simp only [c.gap_left, c.gap_right]

theorem penalize (p q) :
    R.IsCell (D.penalize p) (E.penalize q) (F.penalize (R.penalty p q)) R'
      (D'.penalize (p.push i)) (E'.penalize (q.push j))
      (F'.penalize (R'.penalty (p.push i) (q.push j)))
      i j k where
  left := c.left.penalize p
  right := c.right.penalize q
  out := {
    toFolio := c.out.toFolio
    reg_iff := c.out.reg_iff
    d_eq hz := by
      rw [F.d_penalize hz, F'.d_penalize (c.out.reg hz), F'.d_penalize c.out.reg_bot,
        c.out.d_eq hz, ← c.cost p q]
      abel
  }
  bot := c.bot
  box := c.box

omit c in
private theorem law (h : D'.Crops i D 0) :
    D.law = D'.lawBetween (i ⊥) (i ⊤) :=
  D.lawBetween_congr (funext fun s => by simpa using h.call s)

theorem whole_of_cellConv (t : R'.CellConv D' E' F') : F.law = D.law * E.law := by
  rw [law c.out, law c.left, law c.right, c.bot, c.top]
  exact t (c.left.lo _) (c.right.lo _) c.left.reg_bot c.left.reg_top
    c.right.reg_bot c.right.reg_top

theorem tilted_of_penalty_cellConv
    (t : ∀ p q, R'.CellConv (D'.penalize p) (E'.penalize q)
      (F'.penalize (R'.penalty p q))) :
    R.Tilted D E F :=
  fun p q => (c.penalize p q).whole_of_cellConv (t _ _)

end IsCell

theorem Grid.sliceCell (g : R.Grid D E F)
    {a x b y} [Fact (a ≤ x)] [Fact (b ≤ y)]
    (ha : D.reg a) (hx : D.reg x) (hb : E.reg b) (hy : E.reg y) :
    (R.slice a x b y).IsCell (D.interval ha hx) (E.interval hb hy)
        (F.interval (g.reg_corner ha hx hb hy) (g.reg_box hx hy))
      R D E F Subtype.val Subtype.val Subtype.val where
  left := Degree.Crops.restrict (.icc _ _) ha hx
  right := Degree.Crops.restrict (.icc _ _) hb hy
  out := Degree.Crops.restrict (.icc _ _) _ _
  bot := rfl
  box _ _ := rfl

/-- Transport tilted compatibility across a degree-preserving copy
of the rectangle. -/
theorem Tilted.copy (t : R'.Tilted D' E' F')
    (hd : D'.Crops i D 0) (he : E'.Crops j E 0) (hf : F'.Crops k F 0)
    (i0 : i ⊥ = ⊥) (i1 : i ⊤ = ⊤) (j0 : j ⊥ = ⊥) (j1 : j ⊤ = ⊤)
    (box : ∀ x y, k (R.box x y) = R'.box (i x) (j y)) :
    R.Tilted D E F := by
  have k0 : k ⊥ = ⊥ := by simpa [i0] using box ⊥ ⊥
  have k1 : k ⊤ = ⊤ := by simpa [i1, j1] using box ⊤ ⊤
  have c : R.IsCell D E F R' D' E' F' i j k := {
    left := hd
    right := he
    out := hf
    bot := by simp [k0, i0, j0]
    box x y := by rw [box, k0, bot_sup_eq]
  }
  intro p q
  have cp := c.penalize p q
  rw [IsCell.law cp.out, IsCell.law cp.left, IsCell.law cp.right, i0, i1, j0, j1, k0, k1]
  exact t _ _

end OAI.NumberTheory.BSD.Rect
