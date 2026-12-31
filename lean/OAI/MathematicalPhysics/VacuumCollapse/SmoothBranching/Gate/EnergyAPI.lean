module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Current
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Grow

/-!
# Gate energy estimates (Aj2.1)

A current satisfying `CurrentBounds` and the outflow condition:

* passes subexponential growth from the source, inflow and initial slice to the solution
  on finite slabs, uniformly;
* forces any bounded ancient solution with zero source and inflow to vanish.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

class EnergyAPI : Prop where
  finite {R : Region} {b : Band} {s e : ℕ → V 4 → ℝ} {J : ℕ → V 4 → V 4} {K δ T : ℝ} :
    0 < K → 0 < δ →
    (∀ n, ∀ x ∈ b.zone R 0 n,
      CurrentBounds K δ (x 0 ≤ T) (s n x) (e n x) (J n) x) →
    (∀ n, ∀ x ∈ b.zone R 0 n, x ∉ R.inflow → fderiv ℝ R.rho x (J n x) ≤ 0) →
    SlowSq b R e →
    SlowOn (b.feed R) s →
    (∀ n, ∀ x ∈ b.zone R 0 n, ContinuousAt (s n) x) →
    SlowSq b R s

  vanish {R : Region} {s : V 4 → ℝ} {J : V 4 → V 4} {K δ T hi : ℝ} :
    let D := {x ∈ R.K | x 0 < hi}
    0 < K → 0 < δ →
    (∀ x ∈ D, CurrentBounds K δ (x 0 ≤ T) (s x) 0 J x) →
    (∀ x ∈ D, x ∉ R.inflow → fderiv ℝ R.rho x (J x) ≤ 0) →
    (∃ M, ∀ x ∈ D, |s x| ≤ M) →
    (∀ x ∈ D, x ∈ R.inflow → s x = 0) →
    ∀ x ∈ D, 0 < R.rho x → s x = 0

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
