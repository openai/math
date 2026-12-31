module

public import OAI.GroupTheory.Langlands.GC.GMod.Low
public import OAI.GroupTheory.Langlands.GC.GMod.Pair.Cup

/-!
# Inhomogeneous-coordinate formulas for maps
-/

public section

namespace OAI.GroupTheory.Langlands.GC.GMod

variable {G J : Type} [Group G] [Group J]
  [TopologicalSpace G] [TopologicalSpace J]
  {A B D : GMod G} (r : J →ₜ* G) (f : Hom A B)

theorem eval0_map (x) :
    B.eval0 (f.map.f 0 x) = f.f (A.eval0 x) := rfl

theorem eval1_map (x g) :
    B.eval1 (f.map.f 1 x) g = f.f (A.eval1 x g) := rfl

theorem eval2_map (x g h) :
    B.eval2 (f.map.f 2 x) g h = f.f (A.eval2 x g h) := rfl

theorem eval0_restrict (x) :
    (A.res r).eval0 ((A.restrict r).f 0 x) = A.eval0 x := by
  change x.1 (r 1,()) = _
  rw [map_one]
  rfl

theorem eval1_restrict (x g) :
    (A.res r).eval1 ((A.restrict r).f 1 x) g = A.eval1 x (r g) := by
  change x.1 (r 1,r g,()) = _
  rw [map_one]
  rfl

theorem eval2_restrict (x g h) :
    (A.res r).eval2 ((A.restrict r).f 2 x) g h = A.eval2 x (r g) (r h) := by
  change x.1 (r 1,r g,r (g*h),()) = _
  rw [map_one, map_mul]
  rfl

variable (p : Pair A B D)

theorem Pair.eval2_mul_11 (x y g h) :
    D.eval2 (p.cxPair.mul (show 1+1=2 by rfl) x y) g h =
      p.mul (A.eval1 x g) (B.ρ g (B.eval1 y h)) := by
  change (p.cxPair.mul (show 1+1=2 by rfl) x y).1 (1,g,g*h,()) = _
  rw [Pair.cxPair_val]
  change p.mul (A.eval1 x g) (y.1 (g,g*h,())) = _
  rw [val1, inv_mul_cancel_left]

theorem Pair.eval2_mul_02 (x y g h) :
    D.eval2 (p.cxPair.mul (show 0+2=2 by rfl) x y) g h =
      p.mul (A.eval0 x) (B.eval2 y g h) :=
  p.cxPair_val (show 0+2=2 by rfl) x y (1,g,g*h,())

theorem Pair.eval2_mul_20 (x y g h) :
    D.eval2 (p.cxPair.mul (show 2+0=2 by rfl) x y) g h =
      p.mul (A.eval2 x g h) (B.ρ (g*h) (B.eval0 y)) := by
  change (p.cxPair.mul (show 2+0=2 by rfl) x y).1 (1,g,g*h,()) = _
  rw [Pair.cxPair_val]
  change p.mul (A.eval2 x g h) (y.1 (g*h,())) = _
  rw [val0]

end OAI.GroupTheory.Langlands.GC.GMod
