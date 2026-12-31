module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Sky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit

/-!
# Grouping local states

The local geometry at a place decomposes as the weighted product of
the geometries of its components.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

open EN Lab

variable {K : LabelKit} {R : Arith}

/-- Properties of a single restriction. -/
structure Restricts (N : Sky K R) (v w : R.Place) : Prop where
  sun {A} (x : State N.gen A) : N.res w (N.sun v x) = N.sun w x
  zero (A) : N.res w (0 : State (N.loc v) A) = 0
  push {A B} (e : Gate A B) (x : State (N.loc v) A) :
    N.res w (push e x) = push e (N.res w x)
  tens {A B} (x : State (N.loc v) A) (y : State (N.loc v) B) :
    N.res w (x ⊗ₑ y) = N.res w x ⊗ₑ N.res w y
  warm {A} (x : State (N.loc v) A) (t) : N.res w (warm x t) = warm (N.res w x) t
  reg {A} {x : State (N.loc v) A} : N.reg x → N.reg (N.res w x)
  eval (ω : w.Eval) {A} {x y : State (N.loc v) A} :
    N.reg x → N.reg y →
    dist (N.eval ω (N.res w x)) (N.eval ω (N.res w y)) =
      dist (N.eval (ω.expand v) x) (N.eval (ω.expand v) y)

class Grouped (N : Sky K R) : Prop where
  restricts {v w : R.Place} : w.SectorOf v → N.Restricts v w
  res_self {v A} (x : State (N.loc v) A) : N.res v x = x
  res_res {u v w : R.Place} (hv : v.SectorOf u) (hw : w.SectorOf v)
      {A} (x : State (N.loc u) A) : N.res w (N.res v x) = N.res w x
  dist_sq {ι : Type} [Fintype ι] {f : ι → R.Place} {v : R.Place} (h : v.Groups f)
      {A} (x y : State (N.loc v) A) :
    v.weight * dist x y ^ 2 =
      ∑ i, (f i).weight * dist (N.res (f i) x) (N.res (f i) y) ^ 2
  exists_state {ι : Type} {f : ι → R.Place} {v : R.Place} (h : v.Groups f)
      {A} (x : ∀ i, State (N.loc (f i)) A) :
    ∃ z : State (N.loc v) A, ∀ i, N.res (f i) z = x i
  reg_of_parts {ι : Type} {f : ι → R.Place} {v : R.Place} (h : v.Groups f)
      {A} (x : State (N.loc v) A) :
    (∀ i, N.reg (N.res (f i) x)) → N.reg x

theorem restricts (N : Sky K R) [N.Grouped] {v w : R.Place}
    (h : w.SectorOf v) : N.Restricts v w :=
  Grouped.restricts h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky
