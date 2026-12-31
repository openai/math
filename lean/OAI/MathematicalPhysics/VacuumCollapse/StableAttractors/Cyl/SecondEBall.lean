module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDynamics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import Mathlib.Analysis.Real.Pi.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod

-- internal

/-!
# Cylinder spatial domain and wave outflow
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Wave

/-- Wave boundary condition on each cylinder. -/
def Side.boundary : Side → Boundary
  | .inner => .out
  | .outer => .supp

theorem ball_cylDomain_pi {r : ℝ} (hp : 0 < r) (hr : r < Real.pi) :
    CylDomain (ball r) := /-impl-/ by
  refine ⟨ball_compact _, ball_lip hp, fun x hx => ?_⟩
  rw [Torus.interior_cube, Metric.mem_ball, dist_zero_right]
  exact ((norm_le_len x).trans hx).trans_lt hr

theorem ball_cylDomain {r : ℝ} (hp : 0 < r) (hr : r ≤ 2) :
    CylDomain (ball r) := /-impl-/
  ball_cylDomain_pi hp (by linarith [Real.pi_gt_three])

theorem unit_cylDomain : CylDomain (ball 1) :=
  ball_cylDomain (by norm_num) (by norm_num)

/-- Barrier criterion on radial cylinder. -/
theorem ball_barrier {r t u : ℝ} {q : X 4 → WP} {s : Side} (hr : 0 < r)
    (h : ∀ x : X 4, x 0 ∈ Set.Icc t u → rad x = r →
      ∀ v, Timelike (q x).metric dtCov v → s.sign * fderiv ℝ rad x v < 0) :
    s.boundary.Barrier q (ball r) t u := /-impl-/ by
  rintro x ⟨ht, hx⟩
  rw [(ball_compact r).isClosed.frontier_eq, ball_interior] at hx
  have hrx : rad x = r := le_antisymm hx.1 (le_of_not_gt hx.2)
  have hd := (rad_cAt (k := 1) (hrx.symm ▸ hr)).differentiableAt (by simp)
  cases s with
  | inner =>
    refine ⟨rad, hd, ?_, fun v hv => ?_⟩
    · rw [hrx]
      exact Filter.mem_of_superset self_mem_nhdsWithin (fun _ hy => hy.2)
    · simpa [Side.sign] using h x ht hrx v hv
  | outer =>
    refine ⟨-rad, hd.neg, ?_, fun v hv => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : r < rad y := lt_of_not_ge hy.2
      exact neg_le_neg (hrx.le.trans hy'.le)
    · simpa [Side.sign, fderiv_neg] using h x ht hrx v hv

theorem GoodSide.rim_nonzero {k : ℕ∞} {g : GField} {s : Side} {x v : X 4}
    (h : GoodSide k s g) (hx : rad x = 1) (hv : Future (g x) dtCov v) (hne : v ≠ 0) :
    s.sign * fderiv ℝ rad x v < 0 := /-impl-/ by
  have ht := (h.good x hx.le).eventually_temporal.self_of_nhds
  have hp := ht.dot_pos hv hne
  rw [dtCov_dot] at hp
  have hw := h.rim x _ hx (hv.smul (inv_pos.mpr hp).le) (by simp [hp.ne'])
  rw [map_smul, smul_eq_mul, mul_left_comm] at hw
  exact neg_of_mul_neg_right hw (inv_pos.mpr hp).le

theorem GoodSide.barrier {k : ℕ∞} {g : GField} {q : X 4 → WP} {s : Side} {t u : ℝ}
    (h : GoodSide k s g)
    (hp : ∀ x ∈ cyl (ball 1) t u, q x = wpOf (g x)) :
    s.boundary.Barrier q (ball 1) t u := /-impl-/ by
  refine ball_barrier zero_lt_one fun x ht hx v hv => ?_
  rw [hp x ⟨ht, hx.le⟩] at hv
  have hv' := (h.good x hx.le).eventually_temporal.self_of_nhds.wpOf_timelike.mp hv
  exact h.rim_nonzero hx hv'.future hv'.ne

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
