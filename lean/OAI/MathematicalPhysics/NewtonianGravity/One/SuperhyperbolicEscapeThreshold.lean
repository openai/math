module

public import Mathlib
public import OAI.MathematicalPhysics.NewtonianGravity.One.NewtonianEscapeThreshold

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

open OAI.MathematicalPhysics.NewtonianGravity (V Config Phase Mass)

namespace OAI.MathematicalPhysics.NewtonianMotion

/-- Through four bodies, almost every launch is global and has a limiting
position divided by elapsed time in each direction. -/
theorem almostEverywhereAsymptoticVelocity {n d : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 4)
    (hd : d = 2 ∨ d = 3) (m : Mass (Fin n)) (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : Phase (Fin n) d ∂volume, ∃ f, IsNewtonianMotion m z univ f ∧
      (∃ v, Tendsto (fun t => t⁻¹ • (f t).1) atTop (𝓝 v)) ∧
      (∃ v, Tendsto (fun t => t⁻¹ • (f (-t)).1) atTop (𝓝 v)) := by
  have h := (NewtonianGravity.One.thresholds.anyMass (m := m) (l := .lab) hn hd hm trivial).ae_normal hn'
  rw [m.vol_lab (by omega), Measure.ae_ennreal_smul_measure_eq (NewtonianGravity.Mass.Pos.scaling_pos hm d).ne'] at h
  exact h.mono fun _ hz =>
    ⟨_, motion_of_times m (all_times_of_complete m fun s => (hz s).2.1),
      (hz .future).2.2, (hz .past).2.2⟩

/-- From five bodies on, a positive volume of global trajectories has
diameter growing faster than linearly in both time directions. -/
theorem positiveVolumeSuperhyperbolic {n d : ℕ} (hn : 5 ≤ n) (hd : d = 2 ∨ d = 3)
    (m : Mass (Fin n)) (hm : ∀ i, 0 < m i) :
    0 < volume {z : Phase (Fin n) d | ∃ f, IsNewtonianMotion m z univ f ∧
      Tendsto (fun t => Metric.diam (range (f t).1) / t) atTop atTop ∧
      Tendsto (fun t => Metric.diam (range (f (-t)).1) / t) atTop atTop} := by
  have h := (NewtonianGravity.One.thresholds.anyMass (m := m) (l := .lab) (by omega) hd hm trivial).pos_super hn
  rw [m.vol_lab (by omega), Measure.smul_apply, smul_eq_mul] at h
  refine lt_of_lt_of_le (pos_of_mul_pos_right h zero_le) (measure_mono ?_)
  intro z hz
  exact ⟨_, motion_of_times m (all_times_of_complete m fun s => (hz s).2.1),
    (hz .future).2.2, (hz .past).2.2⟩

end OAI.MathematicalPhysics.NewtonianMotion
