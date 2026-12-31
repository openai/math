module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunStep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFreq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSpeed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# One-step motion envelope
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

open scoped Dominance Price
open Scan Run

/-- A glide within the step: bounded motion in phase (log frequency) along
the exact station trajectory, and to the endpoint. -/
structure Glance (s : Scene) (C d ε : ℝ) (x y : Node) : Prop extends Glide s ε x y where
  duration : y.t - x.t ≤ 2*d
  bound : x.gap y ≤ C*d
  path : ∀ t ∈ Set.uIcc x.t y.t, x.gap (flow s.g t x) ≤ C*d
  dist : dist x.pt y.pt ≤ C*d

/-- Total spatial cost of the step; cases of the reach relation with
controls on the pieces. -/
structure Envelope [Epoch] [Cur] (c : Clock) (R : Region) (C : ℝ) (special : Bool)
    (x y : Node) : Prop where
  left : x.ok
  right : y.ok
  disp : dist x.pt y.pt ≤ C*c.d
  step : Glance R.scene C c.d fuzz x y ∨
    ∃ u v, Glance R.scene C c.d fuzz x u ∧ Glance R.scene C c.d fuzz v y ∧
      dist u.pt v.pt ≤ 2*fuzz ∧
      ((∃ b, Turn R.scene fuzz b u v ∧ Ep.H.val ^ (1.0558 : ℝ) ≤ u.freq) ∨
        (special ∧ u.freq ≤ Ep.H.val ^ (0.99 : ℝ) ∧
         Broad R.rulings (grazing c.S) fuzz u v))

/-- After the geometry is fixed, a uniform constant for motion. -/
theorem envelope : Usually (
    ∀ R, ∃ C : ℝ, 1 ≤ C ∧ ∀ c : Clock, c.Good R →
      Ev (∀ b x y, stepReach c R b x y → Sep c.d x.t y.t → Envelope c R C b x y)) := /-impl-/ by
  refine Scan.rates.mono ?_
  intro e _ R
  obtain ⟨A, h⟩ := Rates.reg R
  obtain ⟨B, hB, bd⟩ := flow_bound A
  let C := 4*B+10
  refine ⟨C, by unfold C; price only [hB], fun c good => ?_⟩
  have small : Ev (10*fuzz ≤ c.d) := by
    dominance only [fuzz.small, good.d_mag, c.eventual]
  evt [h, small]
  intro b x y reach sep
  have d := c.pos
  have wide : (2*B+1)*c.d ≤ C*c.d := by unfold C; price only [d, hB]

  have glance {x y : Node} (g : Glide R.scene fuzz x y) (dur : y.t - x.t ≤ 2*c.d) :
      Glance R.scene C c.d fuzz x y ∧ dist x.pt y.pt ≤ (2*B+1)*c.d := by
    have path (t) (ht : t ∈ Set.uIcc x.t y.t) :
        x.gap (flow R.scene.g t x) ≤ 2*B*c.d := by
      apply (bd h g.left t).trans
      rw [mul_comm 2 B, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Set.abs_sub_left_of_mem_uIcc ht).trans ?_) hB.le
      exact abs_le.mpr ⟨by price only [g.forward, small, d], dur⟩
    have bound : x.gap y ≤ (2*B+1)*c.d := by
      apply (Node.gap_triangle _ (flow R.scene.g y.t x) _).trans
      rw [add_mul, one_mul]
      exact add_le_add (path _ Set.right_mem_uIcc) (g.gap.trans (by price only [small, d]))
    have dist := Node.dist_pt_le_gap.trans bound
    refine ⟨⟨g, dur, bound.trans wide, ?_, dist.trans wide⟩, dist⟩
    exact fun t ht => (path t ht).trans (by unfold C; price only [d, hB])

  rcases reach with g | ⟨u, v, g, g', join⟩
  · have h := (glance g (by price only [sep.2, d])).1
    exact ⟨g.left, g.right, h.dist, .inl h⟩
  · have dist : dist u.pt v.pt ≤ 2*fuzz := by
      rw [two_mul]
      rcases join with ⟨_, h, _⟩ | ⟨_, _, _, _, _, _, h, h', _⟩
      · exact (dist_triangle_right ..).trans (add_le_add h.left_pt h.right_pt)
      · exact (dist_triangle_right ..).trans (add_le_add h h')
    have dt : u.t - v.t ≤ 2*fuzz :=
      (le_abs_self _).trans ((dist_le_pi_dist u.pt v.pt 0).trans dist)
    obtain ⟨i, id⟩ := glance g (by price only [dt, g'.forward, sep.2, small, d])
    obtain ⟨j, jd⟩ := glance g' (by price only [dt, g.forward, sep.2, small, d])
    refine ⟨g.left, g'.right, ?_, .inr ⟨u, v, i, j, dist, join⟩⟩
    apply (dist_triangle4 _ u.pt v.pt _).trans
    unfold C
    price only [id, dist, jd, small, d]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
