module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLTwo

/-!
# Local trace inequality for a wave field

In place of frequency decomposition as in Drift.2, a physical-space
estimate. The price is logarithmic in `s` and the RHS norm is
spacetime L² of the field, first derivatives and second-order
(wave) residual, plus one extra derivative divided by `s`.
The estimate is for L¹ in time of the sup, with “time”
even allowed to be an arbitrary regular function.

For the result see `bound` in `API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTrace

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER MeasureTheory

/-- Wave operator applied to the field, normalized so `∂₀∂₀` has coefficient one. -/
def force (g : TenF) (u : X 4 → ℝ) (x : X 4) :=
  pds [0, 0] u x - (wp (g x)).acc u x

def bundle (g : TenF) (u : X 4 → ℝ) (x : X 4) :=
  (u x, grad4 u x, force g u x)

def data (g : TenF) (s : ℝ) (u : X 4 → ℝ) (x : X 4) :=
  (bundle g u x, s⁻¹ • grad4 (bundle g u) x)

/-- Estimate of field amplitude on `K` by spacetime norms on `Ω`:
a majorant depending only on “time,” with controlled L¹ norm. -/
def Bound (g : TenF) (K Ω : Set (X 4)) (τ : X 4 → ℝ) :=
  ∃ C : ℝ, 0 < C ∧
    ∀ u : X 4 → ℝ, COn 20 u Ω → ∀ s η : ℝ, 2 ≤ s → 0 < η →
      norm2 (volume.restrict Ω) (data g s u) ≤ η →
      ∃ w : ℝ → ℝ, Continuous w ∧ HasCompactSupport w ∧ (∀ t, 0 ≤ w t) ∧
        (∫ t, w t) ≤ C * (1 + Real.log s) * η ∧
        ∀ x ∈ K, |u x| ≤ w (τ x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTrace
