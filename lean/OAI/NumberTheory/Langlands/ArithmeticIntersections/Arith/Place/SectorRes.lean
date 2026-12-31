module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow

/-! # Sector restriction on local lattices -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
open scoped Ac
variable {R : Arith} (u v : R.Place)

/-- Restriction of lattices to a subplace. -/
def resLat {A} (x : u.Lat A) : v.Lat A :=
  Classical.epsilon fun y =>
    ∀ a b (X : Sb (u.reduce a b A.obj)), x = u.grow a b A X →
      y = v.grow a b A ((u.partOut v a b A.obj).push X)

