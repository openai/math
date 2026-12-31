module

public import OAI.NumberTheory.Langlands.CAT0Defs

/-!
# Additional definitions for CAT(0) cones

* `ConeOpposite u v`: u and v are endpoints of a line (`u = v = 0` allowed)
* `ConeParallel u v x`: x is in its parallel set
* `ConeTransverse u v x`: x is transverse
* `coneLine u v a`: point on line at signed parameter a
* `IsGeoCone s`: convex subcone
* `ConeContraction f`: nonexpanding homogeneous map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {X Y : Type*} [Dist X] [Zero X] [Dist Y] [Zero Y]

/-- Opposite points determine a line (allow the zero pair). -/
def ConeOpposite (u v : X) : Prop := coneAdd u v = 0

/-- Membership in the parallel set. -/
structure ConeParallel (u v x : X) : Prop where
  opp : ConeOpposite u v
  eq : pairing x u + pairing x v = 0

/-- Membership in the transverse slice. -/
structure ConeTransverse (u v x : X) : Prop where
  opp : ConeOpposite u v
  left : pairing x u = 0
  right : pairing x v = 0

/-- Line with +1 value u and -1 value v. -/
def coneLine (u v : X) (a : ℝ) : X :=
  if 0 ≤ a then dilate a u else dilate (-a) v

/-- Convex subcone (containing zero). -/
structure IsGeoCone (s : Set X) : Prop where
  zero_mem : 0 ∈ s
  add_mem : ∀ ⦃x y⦄, x ∈ s → y ∈ s → coneAdd x y ∈ s
  dilate_mem : ∀ (a : ℝ) ⦃x⦄, x ∈ s → dilate a x ∈ s

/-- Homogeneous nonexpanding map. -/
structure ConeContraction (f : X → Y) : Prop where
  dist_le : ∀ x y, dist (f x) (f y) ≤ dist x y
  map_dilate : ∀ a x, f (dilate a x) = dilate a (f x)

end OAI.NumberTheory.Langlands
