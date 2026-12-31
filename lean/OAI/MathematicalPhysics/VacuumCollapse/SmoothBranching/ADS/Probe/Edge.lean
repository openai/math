module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond.ProbeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.ProbeAPI

/-!
# Metric localization via time contraction

The high-low gravitational calibration needs localized metric
representatives, compatible with quartic Green identities and estimates.
See `Diamond.ProbeAPI` and `Ward.ProbeAPI` for the two sides of this
statement. The proof uses the Cartan correspondence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe

set_option autoImplicit false

@[expose] public section
noncomputable section

open Diamond Ward Filter RSec
open scoped Matrix.Norms.Elementwise

class EdgeTheory : Prop where
  exists_note {a : ℕ → GravOsc} {Z : Delay.Tw} {p : ℕ} (h : Contracts a Z p) :
    ∃ u : ℕ → TDisk, (∀ m, Note (a m) (u m)) ∧
      ∀ k N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, ∀ x ∈ tube,
        jnorm k (u m) x * weight Z (n p m) 1 x ^ N ≤ C * n p m ^ ((k : ℝ) + 0.25)

export EdgeTheory (exists_note)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Probe
