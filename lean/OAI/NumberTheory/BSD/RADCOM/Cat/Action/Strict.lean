module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Rectangle

/-! # Maps preserving the action strictly -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Action
open Ob Arr Cut

variable {R N : Sheet} [R.Ab] [N.Ab] [N.Tensor]

section
variable {S M : Sheet} [S.Ab] [M.Ab] [M.Tensor]

/-- The maps intertwine actions. -/
structure To (a : R.Action N) (b : S.Action M) (F : R.Map S) (G : N.Map M) : Prop where
  arr (f g) : F.arr (f ⋆[a] g) = F.arr f ⋆[b] G.arr g

variable {a : R.Action N} {b : S.Action M} {F : R.Map S} {G : N.Map M}

theorem To.ob (h : a.To b F G) (X : R.Ob) (Y : N.Ob) :
    F.ob (X ⋆[a] Y) = F.ob X ⋆[b] G.ob Y := by
  simpa only [Map.src_arr, src_star, src_id] using congrArg Arr.src (h.arr X.id Y.id)

theorem To.cut [N.Rectangle] [M.Rectangle] [F.Total] [G.Total] [F.PP] [G.PP]
    (h : a.To b F G) (U : R.Cut) (V : N.Cut) :
    F.cut (U ⋆[a] V) = F.cut U ⋆[b] G.cut V := by
  induction U using Cut.induction_sup with
  | sup _ _ h k => rw [sup_star_cut, Map.cut_sup, Map.cut_sup, sup_star_cut, h, k]
  | single X U u =>
    induction V using Cut.induction_sup with
    | sup _ _ h k => rw [star_sup_cut, Map.cut_sup, Map.cut_sup, star_sup_cut, h, k]
    | single Y V v =>
      rwₒ [← Ob.im_incl u, ← Ob.im_incl v, ← im_star, Map.cut_im, h.arr, im_star,
        Map.cut_im, Map.cut_im]

end

variable {M : Sheet} [M.Tensor]

/-- The maps intertwine action with tensor. -/
structure Point (a : R.Action N) (F : R.Map M) (G : N.Map M) : Prop where
  arr (f g) : F.arr (f ⋆[a] g) = F.arr f * G.arr g

variable {a : R.Action N} {F : R.Map M} {G : N.Map M}

theorem Point.ob (h : a.Point F G) (X : R.Ob) (Y : N.Ob) :
    F.ob (X ⋆[a] Y) = F.ob X * G.ob Y := by
  simpa only [Map.src_arr, src_star, src_mul, src_id] using congrArg Arr.src (h.arr X.id Y.id)

theorem Point.cut [N.Rectangle] [M.Rectangle] [F.Total] [G.Total] [F.PP] [G.PP]
    (h : a.Point F G) (U : R.Cut) (V : N.Cut) :
    F.cut (U ⋆[a] V) = F.cut U * G.cut V := by
  induction U using Cut.induction_sup with
  | sup _ _ h k => rw [sup_star_cut, Map.cut_sup, Map.cut_sup, sup_mul_cut, h, k]
  | single X U u =>
    induction V using Cut.induction_sup with
    | sup _ _ h k => rw [star_sup_cut, Map.cut_sup, Map.cut_sup, mul_sup_cut, h, k]
    | single Y V v =>
      rwₒ [← Ob.im_incl u, ← Ob.im_incl v, ← im_star, Map.cut_im, h.arr, im_mul,
        Map.cut_im, Map.cut_im]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Action
