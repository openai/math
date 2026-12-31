module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Theory

/-!
# Exact static and analytic/computable examples, in harmonic-radius marking

As well as `Ana.AnalyticExamples` in isotropic marking, one can obtain
examples with tails relative to the exact static member of the Kerr family
in the Zd convention. Both give Schwarzschild; this version uses literally
the radius “Boyer–Lindquist radius minus mass”.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed

set_option autoImplicit false
@[expose] public section
noncomputable section

def HarmonicExamples (v : Set (ℝ × V 3 × Data)) (m : ℚ) : Prop :=
  ∃ d e : Data,
    ((m : ℝ), 0, d) ∈ v ∧ ((m : ℝ), 0, e) ∈ v ∧
    Exact m 0 0 d ∧ Spark m 0 0 e ∧
    (∀ k, Wide k d ∧ Strong k m 0 d) ∧ (∀ k, Wide k e ∧ Strong k m 0 e)

class HarmonicAPI : Prop where
  build {j : ℕ} {v : Set (ℝ × V 3 × Data)} {d : Data} {m : ℚ} {R : ℝ}
    (hj : 100 ≤ j) (hv : StrongOpen j v) (hd : ((m : ℝ), 0, d) ∈ v)
    (hs : d.StaticEnd m R) (hw : Launch.SpliceWitness d) : HarmonicExamples v m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed
