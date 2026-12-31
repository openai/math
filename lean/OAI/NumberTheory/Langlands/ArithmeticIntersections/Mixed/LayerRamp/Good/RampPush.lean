module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampOrd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.GrowLink

/-!
# Ramp images
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace LayerRamp.Good

open Arith Set
variable {R : Arith} [Full R] [HaveCanSpec] {X : R.Bundle}
  {u : LayerRamp X} (hu : u.Good) {v : R.Place} {t : ℝ}
include hu

theorem win_le_iff (ht : 0 ≤ t) {B} :
    u.win v t ≤ B ↔ ∀ s ∈ Ioc (0:ℝ) 1,
      (v.slide 0 (s*t) 0 t X.obj).push (v.canSpec.sp 0 (s*t) X (u.level s)) ≤ B := by
  rw [← v.grow_le_grow 0 t X]
  change u.lat v t ≤ _ ↔ _
  rw [hu.lat_le_iff v ht]
  refine forall₂_congr fun s hs => ?_
  have h : 0 ≤ s*t := mul_nonneg hs.1.le ht
  have h' : s*t ≤ t := mul_le_of_le_one_left ht hs.2
  conv_rhs => rw [← v.grow_le_grow 0 t X, v.grow_prefix_slide h h']
  rfl

theorem push_win {Y : R.Bundle} {d : LayerRamp Y} (hd : d.Good)
    (f : Mor X.obj Y.obj) (ht : 0 ≤ t)
    (h : ∀ s ∈ Ioc (0:ℝ) 1,
      ((v.reduce 0 (s*t)).map f).push (v.canSpec.sp 0 (s*t) X (u.level s)) =
        v.canSpec.sp 0 (s*t) Y (d.level s)) :
    ((v.reduce 0 t).map f).push (u.win v t) = d.win v t := by
  apply eq_of_forall_ge_iff
  intro Z
  rw [Mor.push_le_iff, hu.win_le_iff ht, hd.win_le_iff ht]
  refine forall₂_congr fun s hs => ?_
  rw [← Mor.push_le_iff, ← Mor.seq_push, ← v.slide_nat, Mor.seq_push, h s hs]

end LayerRamp.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
