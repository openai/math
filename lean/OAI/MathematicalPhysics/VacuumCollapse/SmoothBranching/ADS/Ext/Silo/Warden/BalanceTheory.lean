module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Continuous realizations preserving compact period lattices

API including scalar and metric versions. Periods before refinement
are specified by time frequency and axial order. This can be followed
by clipping, filtering, etc.; here only continuity is asked and only
liftability (not bandwidth) is required of the K field.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Ultra
open scoped Matrix

/-- Continuous models with exact lattice symmetries. -/
class BalanceTheory : Prop where
  scalar : ∀ [Zoom] {f m : K} {fr mr : Hy ℝ},
    0 < f → 0 < m → Reads f fr → Reads m mr → Ev (∃ n : ℕ, (mr : ℝ) = n) →
    ∀ {g : KV 4 → K}, Lifts g →
    (∀ t, IntK (f * t / (2 * K.pi)) → ∀ x, g (AxK.shiftT t x) = g x) →
    (∀ z, IntK (m * z / (2 * K.pi)) → ∀ x, g (AxK.rot z x) = g x) →
    ∃ G : Hy (V 4 → ℝ), Models g G ∧ Ev (Continuous (G : V 4 → ℝ) ∧
      (∀ t : ℝ, (∃ n : ℤ, fr * t / (2 * Real.pi) = n) → ∀ x, G (Ax.shiftT t x) = G x) ∧
      (∀ z : ℝ, (∃ n : ℤ, mr * z / (2 * Real.pi) = n) → ∀ x, G (Ax.rot z x) = G x))
  cloth : ∀ [Zoom] {f m : K} {fr mr : Hy ℝ},
    0 < f → 0 < m → Reads f fr → Reads m mr → Ev (∃ n : ℕ, (mr : ℝ) = n) →
    ∀ {g : KV 4 → KMat 4 4}, Lifts g →
    (∀ t, IntK (f * t / (2 * K.pi)) → ∀ x, g (AxK.shiftT t x) = g x) →
    (∀ z, IntK (m * z / (2 * K.pi)) → ∀ x,
      g (AxK.rot z x) = AxK.rotM z * g x * (AxK.rotM z)ᵀ) →
    ∃ G : Hy (V 4 → Mat 4 4), Models g G ∧ Ev (Continuous (G : V 4 → Mat 4 4) ∧
      (∀ t : ℝ, (∃ n : ℤ, fr * t / (2 * Real.pi) = n) → ∀ x, G (Ax.shiftT t x) = G x) ∧
      (∀ z : ℝ, (∃ n : ℤ, mr * z / (2 * Real.pi) = n) → ∀ x,
        G (Ax.rot z x) = Ax.rotM z * G x * (Ax.rotM z)ᵀ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
