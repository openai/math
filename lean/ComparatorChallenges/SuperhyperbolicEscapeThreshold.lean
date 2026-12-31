module

public import Mathlib

/-!
# The five-body threshold for superhyperbolic escape
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace OAI.MathematicalPhysics.NewtonianGravity

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Config (ι : Type) (d : ℕ) := ι → V d
abbrev Phase (ι : Type) (d : ℕ) := Config ι d × Config ι d
abbrev Mass (ι : Type) := ι → ℝ

end OAI.MathematicalPhysics.NewtonianGravity

open OAI.MathematicalPhysics.NewtonianGravity (V Config Phase Mass)

namespace OAI.MathematicalPhysics.NewtonianMotion

/-- Collision-free Newtonian motion in units with G = 1. The state consists
of positions and velocities. The diagonal summand vanishes. -/
def IsNewtonianMotion {n d : ℕ} (m : Mass (Fin n)) (z : Phase (Fin n) d)
    (I : Set ℝ) (f : ℝ → Phase (Fin n) d) : Prop :=
  f 0 = z ∧ ∀ t ∈ I, Function.Injective (f t).1 ∧
    HasDerivAt f ((f t).2, fun i =>
      ∑ j, m j • ((‖(f t).1 j - (f t).1 i‖ ^ 3)⁻¹ • ((f t).1 j - (f t).1 i))) t

/-- Through four bodies, almost every launch is global and has a limiting
position divided by elapsed time in each direction. -/
theorem almostEverywhereAsymptoticVelocity {n d : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 4)
    (hd : d = 2 ∨ d = 3) (m : Mass (Fin n)) (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : Phase (Fin n) d ∂volume, ∃ f, IsNewtonianMotion m z univ f ∧
      (∃ v, Tendsto (fun t => t⁻¹ • (f t).1) atTop (𝓝 v)) ∧
      (∃ v, Tendsto (fun t => t⁻¹ • (f (-t)).1) atTop (𝓝 v)) := by
  sorry

/-- From five bodies on, a positive volume of global trajectories has
diameter growing faster than linearly in both time directions. -/
theorem positiveVolumeSuperhyperbolic {n d : ℕ} (hn : 5 ≤ n) (hd : d = 2 ∨ d = 3)
    (m : Mass (Fin n)) (hm : ∀ i, 0 < m i) :
    0 < volume {z : Phase (Fin n) d | ∃ f, IsNewtonianMotion m z univ f ∧
      Tendsto (fun t => Metric.diam (range (f t).1) / t) atTop atTop ∧
      Tendsto (fun t => Metric.diam (range (f (-t)).1) / t) atTop atTop} := by
  sorry

end OAI.MathematicalPhysics.NewtonianMotion
