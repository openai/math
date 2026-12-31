module

public import OAI.NumberTheory.Langlands.Charts.Witness
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Menu.Bites
public import OAI.NumberTheory.Langlands.LMS.Subsystem

/-!
# Small chart recovery
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom.Menu

open Arith Measurements Conservatory
open scoped Ac PF.PrimeCentral

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] {D : Type}
variable {c : Conservatory B} {p : Nat.Primes} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable (m : Menu c p L)

@[implicit_reducible] def charts : Charts L.cat where
  carrier A := {x : c.Cloud p L A // m.Bite x}
  origin A := ⟨_,.origin A⟩
  shift x t := ⟨_,x.property.shift t⟩
  act g x := ⟨_,x.property.act g⟩
  sum h x y := ⟨_,x.property.sum y.property h⟩
  mul x y := ⟨_,x.property.mul y.property⟩

@[implicit_reducible] def price (i : c.Sky p) : m.charts.Price where
  p x f y := ((c.harp i).film L).price (x.val.chart i) f (y.val.chart i)

variable [Finite D] [HaveSys] (r : c.Roof p L) (i : c.Sky p)


@[implicit_reducible] def recover : (m.price i).Recovery where
  S := (m.part r i).system
  map x := ⟨r.send x.val i,LMS.span_has ⟨x.val,x.property,rfl⟩⟩
  map_origin A := Subtype.ext ((r.k i).map_origin A)
  map_shift x _ := Subtype.ext ((r.k i).map_shift (x.val.chart i) _)
  map_act _ x := Subtype.ext ((r.k i).map_act _ (x.val.chart i))
  map_sum _ x y := Subtype.ext ((r.k i).map_sum _ (x.val.chart i) (y.val.chart i))
  map_mul x y := Subtype.ext ((r.k i).map_mul (x.val.chart i) (y.val.chart i))
  convolution x x' y y' := (r.k i).convolution x.val x'.val y.val y'.val
  exp_bound x y _ hj := (r.k i).exp_bound (x.val.chart i) (y.val.chart i) hj
  expansion x y := (r.k i).expansion (x.val.chart i) (y.val.chart i)
  lower x y _ hj := (r.k i).lower (x.val.chart i) (y.val.chart i) hj
  upper x y _ hj := (r.k i).upper (x.val.chart i) (y.val.chart i) hj
  order x y h := (r.k i).order (x.val.chart i) (y.val.chart i) h

theorem generates :
    (m.recover r i).S.Generates (fun y => ∃ x, (m.recover r i).map x = y) := by
  intro F h
  refine LMS.span_generates _ F ?_
  rintro _ y ⟨x,bite,g⟩
  exact h ⟨⟨x,bite⟩,Subtype.ext g⟩


section
omit [Finite D] [HaveSys]
variable {m}

@[implicit_reducible] def eval {A} (x : m.charts A) : ((c.harp i).film L).charts A :=
  x.val.chart i

variable (m)

private def here (R : ((c.harp i).film L).charts.Rel) : m.charts.Rel where
  holds x f y := R (eval i x) f (eval i y)

private lemma stable {R : ((c.harp i).film L).charts.Rel} (s : R.Stable) : (here m i R).Stable where
  sum_left h k z w := s.sum_left h k (eval i z) w
  sum_right h k z w := s.sum_right h k (eval i z) w
  mul_left h z w := s.mul_left h (eval i z) w
  mul_right h z w := s.mul_right h (eval i z) w
  shift h t w := s.shift h t w

variable {A F : Row L.cat} {x : m.charts A} {y : m.charts F} {f : Mor A.obj F.obj}

theorem left (w : ((c.harp i).film L).price.Left (eval i x) f (eval i y)) :
    (m.price i).Left x f y :=
  ⟨here m i ((c.harp i).film L).price.Left, ⟨stable m i ((c.harp i).film L).price.okLeft.toStable,
    fun h k _ _ _ w' g z _ hj => ((c.harp i).film L).price.okLeft.mono h k w' g (eval i z) hj⟩, w⟩

theorem right (w : ((c.harp i).film L).price.Right (eval i x) f (eval i y)) :
    (m.price i).Right x f y :=
  ⟨here m i ((c.harp i).film L).price.Right, ⟨stable m i ((c.harp i).film L).price.okRight.toStable,
    fun h k _ _ _ w' g z _ hj => ((c.harp i).film L).price.okRight.mono h k w' g (eval i z) hj⟩, w⟩


private lemma iso {R : ((c.harp i).film L).charts.Rel} {S : m.charts.Rel}
    (w : ∀ {a b} {u : m.charts a} {v : m.charts b} {g}, R (eval i u) g (eval i v) → S u g v)
    (g : A.Iso F)
    (h : R.Iso (eval i x) g (eval i y)) : S.Iso x g y :=
  ⟨w h.1,w h.2⟩

private lemma structural {R : ((c.harp i).film L).charts.Rel} (h : R.Structural) {S : m.charts.Rel}
    (w : ∀ {a b} {u : m.charts a} {v : m.charts b} {g}, R (eval i u) g (eval i v) → S u g v) :
    S.Structural where
  origin l f := w (h.origin l f)
  inl l x y := w (h.inl l (eval i x) (eval i y))
  inr l x y := w (h.inr l (eval i x) (eval i y))
  fst l x y := w (h.fst l (eval i x) (eval i y))
  snd l x y := w (h.snd l (eval i x) (eval i y))
  diag x := w (h.diag (eval i x))
  codiag x := w (h.codiag (eval i x))
  shift_mono x _ _ le := w (h.shift_mono (eval i x) le)
  act e x := iso m i w _ (h.act e (eval i x))
  mul_one x := iso m i w _ (h.mul_one (eval i x))
  one_mul x := iso m i w _ (h.one_mul (eval i x))
  mul_comm x y := iso m i w _ (h.mul_comm (eval i x) (eval i y))
  mul_assoc x y z := iso m i w _ (h.mul_assoc (eval i x) (eval i y) (eval i z))
  mul_origin A D := iso m i w _ (h.mul_origin A D)
  mul_shift x y s t := iso m i w _ (h.mul_shift (eval i x) (eval i y) s t)
  shift_zero x := iso m i w _ (h.shift_zero (eval i x))
  shift_shift x s t := iso m i w _ (h.shift_shift (eval i x) s t)


theorem good (h : ((c.harp i).film L).price.Good) : (m.price i).Good where
  lower := structural m i h.lower (left m i)
  upper := structural m i h.upper (right m i)
  nonneg l x f y := h.nonneg l (eval i x) f (eval i y)
  zero l x y := h.zero l (eval i x) (eval i y)
  shift_left l x f y := h.shift_left l (eval i x) f (eval i y)
  shift_right l x f y := h.shift_right l (eval i x) f (eval i y)
  partner x := h.partner (eval i x)
  sum k l n x x' f g y y' := h.sum k l n (eval i x) (eval i x') f g (eval i y) (eval i y')
  face k l n x x' f y y' := h.face k l n (eval i x) (eval i x') f (eval i y) (eval i y')
  mul k l x x' f g y y' := h.mul k l (eval i x) (eval i x') f g (eval i y) (eval i y')
  sew k l x f g y := h.sew k l (eval i x) f g (eval i y)
  convex l x f y := h.convex l (eval i x) f (eval i y)

end
end Loom.Menu
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
