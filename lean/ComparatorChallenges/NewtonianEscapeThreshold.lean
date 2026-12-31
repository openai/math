module

public import Mathlib

/-!
# The six-body threshold for finite-time escape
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

/-- Up to five bodies, almost every initial state admits a global solution. -/
theorem almostEverywhereComplete {n d : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 5)
    (hd : d = 2 ∨ d = 3) (m : Mass (Fin n)) (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : Phase (Fin n) d ∂volume, ∃ f, IsNewtonianMotion m z univ f := by
  sorry

/-- From six bodies on, escape to infinity at a finite time T occurs
on a set of positive Lebesgue measure, with T in any prescribed interval. -/
theorem positiveVolumeEscape {n d : ℕ} (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3)
    (m : Mass (Fin n)) (hm : ∀ i, 0 < m i) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    0 < volume {z : Phase (Fin n) d | ∃ T ∈ Ioo a b, ∃ f,
      IsNewtonianMotion m z (Ico 0 T) f ∧
      Tendsto (fun t => Metric.diam (range (f t).1)) (𝓝[<] T) atTop} := by
  sorry

end OAI.MathematicalPhysics.NewtonianMotion
