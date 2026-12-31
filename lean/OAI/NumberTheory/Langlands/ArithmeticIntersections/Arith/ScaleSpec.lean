module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
import OAI.NumberTheory.Langlands.TensorSbBasic

import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-!
# Specialization across scaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {c d : {x : ℝ // 0 < x}}
variable {v : R.Place} {w : (R.scale c).Place}
variable (s : Specialization v) (h : v.Scales w d)

def Specialization.scale (s : Specialization v) (h : v.Scales w d) :
    Specialization w where
  sp a b A X :=
    (h.reduceIso (mul_div_cancel₀ a d.property.ne') (mul_div_cancel₀ b d.property.ne')
      A.obj).hom.push (s.sp (a/d) (b/d) A.unscale X)

private theorem via_pull {C : Ac} [Abel C] {X X' Y Y' : C} {f : Mor X Y} {g : Mor X' Y'}
    {i : IsoA X X'} {j : IsoA Y Y'}
    (k : i.hom ≫ₐ g = f ≫ₐ j.hom) (U : Sb Y) :
    g.pull (j.hom.push U) = i.hom.push (f.pull U) := by
  have e : g ≫ₐ j.inv = i.inv ≫ₐ f := by
    rw [← i.inv_hom_seq g, k]
    simp
  rw [j.push_eq_pull, i.push_eq_pull, ← Mor.seq_pull, ← Mor.seq_pull, e]

namespace Specialization

variable {a b a' b' : ℝ}

theorem scale_sp' (ha : d * a = a') (hb : d * b = b')
    (A : (R.scale c).Bundle) (X : A.Cut) :
    (s.scale h).sp a' b' A X =
      (h.reduceIso ha hb A.obj).hom.push (s.sp a b A.unscale X) := by
  obtain rfl : a = a'/d := (eq_div_iff d.property.ne').mpr ((mul_comm ..).trans ha)
  obtain rfl : b = b'/d := (eq_div_iff d.property.ne').mpr ((mul_comm ..).trans hb)
  rfl

theorem scale_star' (ha : d * a = a') (hb : d * b = b')
    (A : (R.scale c).Bundle) (X : A.Cut) :
    (s.scale h).star a' b' A X =
      (h.shiftIso hb A.obj).hom.push (s.star a b A.unscale X) := by
  rw [star, scale_sp' s h ha hb]
  exact via_pull (h.proj_square ha hb A.obj) _

theorem scale_sp (ha : d * a = a') (hb : d * b = b') (A : R.Bundle) (X : A.Cut) :
    (s.scale h).sp a' b' (A.scale c) X =
      (h.reduceIso ha hb A.obj).hom.push (s.sp a b A X) :=
  s.scale_sp' h ha hb _ _

theorem scale_star (ha : d * a = a') (hb : d * b = b') (A : R.Bundle) (X : A.Cut) :
    (s.scale h).star a' b' (A.scale c) X =
      (h.shiftIso hb A.obj).hom.push (s.star a b A X) :=
  s.scale_star' h ha hb _ _

variable [s.Good]

private theorem tensor_aux (ha : d * a = a') (hb : d * b = b')
    {t t' : ℝ} (ht : 0 ≤ t) (ht' : d * t = t')
    (A B : R.Bundle) (X : A.Cut) (Y : B.Cut)
    (i : Mor (w.shift a' A.obj ⊗ₒ w.shift b' B.obj)
      (w.shift (a'+b') (A.tensor B).obj))
    (hi : (((A.scale c).shift w a').tensor ((B.scale c).shift w b')).map
      (((A.tensor B).scale c).shift w (a'+b')) i = aid _) :
    i.push (((s.scale h).star (a'-t') a' (A.scale c) X).tensor
      ((s.scale h).star (b'-t') b' (B.scale c) Y)) ≤
      (s.scale h).star (a'+b'-t') (a'+b') ((A.tensor B).scale c) (X.tensor Y) := by
  have hab : d * (a+b) = a'+b' := by rw [mul_add, ha, hb]
  have hs {x x' : ℝ} (hx : d * x = x') : d * (x-t) = x'-t' := by rw [mul_sub, hx, ht']
  erw [scale_star s h (hs ha) ha, scale_star s h (hs hb) hb, scale_star s h (hs hab) hab,
      ← Sb.push_tensor, ← Mor.seq_push]
  let f := (h.shiftIso ha A.obj).hom ⊗ₐ (h.shiftIso hb B.obj).hom
  let e := h.shiftIso hab (A.tensor B).obj
  let j := f ≫ₐ i ≫ₐ e.inv
  have hj : ((A.shift v a).tensor (B.shift v b)).map ((A.tensor B).shift v (a+b)) j = aid _ := by
    change (((A.shift v a).scale c).tensor ((B.shift v b).scale c)).map
      (((A.tensor B).shift v (a+b)).scale c) _ = _
    erw [Bundle.map_seq _ (((A.scale c).shift w a').tensor ((B.scale c).shift w b')),
      Bundle.map_seq _ (((A.tensor B).scale c).shift w (a'+b')), hi, h.map_shift_inv hab,
      Bundle.map_tensor, h.map_shift_hom, h.map_shift_hom, tMap_aid, Mor.aid_seq, Mor.aid_seq]
    rfl
  have : f ≫ₐ i = j ≫ₐ e.hom := by
    dsimp only [j]
    erw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  erw [this, Mor.seq_push]
  exact e.hom.push_mono (Good.star_tensor' (s := s) a b ht A B X Y j hj)

omit [s.Good] in
private theorem round (d : {x : ℝ // 0 < x}) (a : ℝ) :
    d * (a/d) = a := mul_div_cancel₀ _ d.property.ne'

instance : (s.scale h).Good where
  len_sp' a b A X := by
    let i := h.reduceIso (round d a) (round d b) A.obj
    let U := s.sp (a/d) (b/d) A.unscale X
    rw [scale_sp' s h (round d a) (round d b)]
    calc
      w.len (i.hom.push U).obj = w.len U.obj :=
        congrArg (· / w.weight) ((R.scale c).deg_push_of_monic i.hom_isIso.monic U)
      _ = d * (width (a/d) (b/d) * R.rank X.obj) := (h.len _).trans (by
        dsimp only [U]
        erw [Good.len_sp']
        rfl)
      _ = _ := by
        rw [← mul_assoc, width, mul_max_of_nonneg _ _ d.property.le, mul_sub, round, round,
          mul_zero]
        rfl
  push_sp_le' a b A B X Y f k := by
    erw [scale_sp' s h (round d a) (round d b), scale_sp' s h (round d a) (round d b),
      ← Mor.seq_push, h.reduce_nat, Mor.seq_push]
    exact Mor.push_mono _ (Good.push_sp_le' (s := s) (a/d) (b/d) A.unscale B.unscale f k)
  pull_star' {a b u} hab hbu A X := by
    erw [scale_star' s h (round d a) (round d u), scale_star' s h (round d a) (round d b),
      via_pull (h.trans_square (round d b) (round d u) A.obj),
      Good.pull_star' ((div_le_div_iff_of_pos_right d.property).mpr hab)
        ((div_le_div_iff_of_pos_right d.property).mpr hbu) A.unscale]
    rfl
  star_sup_range' {a b u} hab hbu A X := by
    let i := h.shiftIso (round d b) A.obj
    erw [scale_star' s h (round d a) (round d u), scale_star' s h (round d b) (round d u),
      ← i.hom_isIso.epic.range_seq, h.trans_square (round d b) (round d u), Mor.range_seq,
      ← Mor.push_sup,
      Good.star_sup_range' ((div_le_div_iff_of_pos_right d.property).mpr hab)
        ((div_le_div_iff_of_pos_right d.property).mpr hbu)]
  star_tensor' a b t ht A B X Y i hi :=
    tensor_aux s h (round d a) (round d b)
      (div_nonneg ht d.property.le) (round d t) A.unscale B.unscale X Y i hi

end Specialization
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
