module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorGrouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSys

/-! # Sector restriction API -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
open MeasureTheory
variable {R : Arith} [HaveSys]

structure SectorSystemLaw (u v : R.Place) : Prop where
  resLat_grow (a b A X) :
    u.resLat v (u.grow a b A X) = v.grow a b A ((u.partOut v a b A.obj).push X)
  res_pt {A : Row R.B} (x : u.Lat A.bdl) : u.res v x.pt = (u.resLat v x).pt
  res_zero (A) : u.res v (0 : u.system A) = 0
  res_shift {A} (x : u.system A) (t) : u.res v (BT.shift x t) = BT.shift (u.res v x) t
  res_act {A B} (e : A.Iso B) (x : u.system A) :
    u.res v (u.system.act e x) = v.system.act e (u.res v x)
  res_sum {A B} (h : A.Same B) (x : u.system A) (y : u.system B) :
    u.res v (u.system.sum h x y) = v.system.sum h (u.res v x) (u.res v y)
  res_mul {A B} (x : u.system A) (y : u.system B) :
    u.res v (u.system.mul x y) = v.system.mul (u.res v x) (u.res v y)
  res_sup {A} (x y : u.system A) : u.res v (x ⊔ y) = u.res v x ⊔ u.res v y
  res_inf {A} (x y : u.system A) : u.res v (x ⊓ y) = u.res v x ⊓ u.res v y
  eval : ∃ f : ∀ e : v.Eval, (e.expand u).system.Embedding e.system,
    (∀ e {A : Row R.B} (x : u.Lat A.bdl),
      f e ((e.expand u).pt x) = e.pt (u.resLat v x)) ∧
    (∀ e (A), Function.Surjective ((f e).toFun (A := A))) ∧
    (∀ {A} (x : u.system A), ∀ᵐ e ∂v.law,
      f e (u.sections.rep x (e.expand u)) = v.sections.rep (u.res v x) e) ∧
    (∀ {A} {x : u.system A}, u.sections.Good x →
      v.sections.Good (u.res v x) ∧
      ∀ e, f e (u.sections.rep x (e.expand u)) = v.sections.rep (u.res v x) e)

structure GroupSystemLaw (u : R.Place) {ι : Type} (v : ι → R.Place) : Prop where
  dist_sq [Fintype ι] {A} (x y : u.system A) :
    u.weight * dist x y ^ 2 =
      ∑ i, (v i).weight * dist (u.res (v i) x) (u.res (v i) y) ^ 2
  onto (A) (x : ∀ i, (v i).system A) :
    ∃ y : u.system A, ∀ i, u.res (v i) y = x i

class SystemGrouping (R : Arith) [HaveSys] : Prop where
  res_self {u : R.Place} {A} (x : u.system A) : u.res u x = x
  res_res {u v w : R.Place} (h : v.SectorOf u) (g : w.SectorOf v)
    {A} (x : u.system A) : v.res w (u.res v x) = u.res w x
  sector {u v : R.Place} : v.SectorOf u → SectorSystemLaw u v
  group {u : R.Place} {ι : Type} {v : ι → R.Place} :
    u.Groups v → GroupSystemLaw u v

variable [SystemGrouping R] {u : R.Place}
lemma Place.SectorOf.system {v : R.Place} (h : v.SectorOf u) :
    SectorSystemLaw u v := SystemGrouping.sector h

lemma Place.Groups.system {ι : Type} {v : ι → R.Place} (h : u.Groups v) :
    GroupSystemLaw u v := SystemGrouping.group h

