module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.BadChipsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

-- internal

/-!
# Chips at scale

The power costs of partitioning a set: cap for the cutoffs and count
of pieces. Convenient when already working with band estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Chips

set_option autoImplicit false

variable {d : ℕ} {K : Scale} {b q : ℝ} {s : ℋ (Set (X d))} {r L : ℋ ℝ}

public theorem make_scale (hr : Ev (0 < r)) (lo : K.Lo (-q) r)
    (hL : K.Bd b L) (nn : Ev (0 ≤ L))
    (hs : Ev (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ L)) :
    Ev ((make s r L).Valid s r) ∧
    K.Bd (d * max (b+q) 0) (Nat.cast (R := ℝ) (make s r L).keys.card) ∧
    ∀ i : ℋ ℕ, (View.all K (X d)).Band 0 q 0 ((make s r L).cut i) := /-impl-/ by
  have spec := ((hr.and nn).and hs).mono fun ⟨⟨hr, nn⟩, hs⟩ => make_spec hr nn hs
  refine ⟨spec.mono And.left, ?_, ?_⟩
  · have v : K.Bd (max (b+q) 0) (100 * (1 + L / r)) := by
      simpa only [sub_neg_eq_add, max_comm, zero_add] using
        (K.const_bd 100).mul ((K.const_bd 1).add_max (hL.div lo))
    rw [mul_comm]
    refine (v.pow d).mono_left ?_
    evt [spec]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact spec.2.trans (le_abs_self _)
  · refine fun i => View.Band.of_sym fun x _ => ?_
    simp only [View.all, Real.rpow_zero, mul_one]
    exact (make_sym s L hr i x).of_ordinary.cost (fun _ => by simpa only [neg_neg] using lo.inv.dom)

/-- Applied to any set in a ball with controlled radius. -/
public theorem on_ball {x : ℋ (X d)} (hr : Ev (0 < r)) (lo : K.Lo (-q) r)
    (hL : K.Bd b L) (hs : Ev (s ⊆ Metric.closedBall x L)) :
    ∃ c : ℋ (Chips d), Ev (c.Valid s r) ∧
      K.Bd (d * max (b+q) 0) (Nat.cast (R := ℝ) c.keys.card) ∧
      ∀ i : ℋ ℕ, (View.all K (X d)).Band 0 q 0 (c.cut i) := /-impl-/ by
  have bound : K.Bd b (|L| + |L|) := hL.norm.add hL.norm
  refine ⟨_, make_scale hr lo bound (.all (by intro; positivity)) ?_⟩
  evt [hs]
  have rad y (hy : y ∈ s) : dist y x ≤ |L| :=
    (Metric.mem_closedBall.mp (hs hy)).trans (le_abs_self _)
  exact fun y hy z hz => (dist_triangle_right ..).trans (add_le_add (rad y hy) (rad z hz))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Chips
