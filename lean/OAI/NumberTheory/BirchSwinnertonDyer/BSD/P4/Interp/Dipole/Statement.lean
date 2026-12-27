module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Taylor

/-! # Cost of recovery by jets -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
open Ad.RS Metric

noncomputable def fee (K M r : ℝ) : ℝ :=
  2 + 8*K*M^3 + (2-Real.log r)*2*M^2

variable {X : Type} [TopologicalSpace X] [Surface X] {ι : Type}

/-- Recover disk norms at rate L if reading through the indicated orders (inclusive).
Section = holomorphic function g away from centers, represented by f_i near center i;
d_i is its allowed pole order. Disk parameter has radius r since applications
typically use a fixed coordinate and restrict to a small disk for geometric reasons.
Taylor coefficients here refer to that coordinate. -/
def Recovers (H : Config X ι) (r : ℝ) (d s : ι → ℕ) (L : ℝ) : Prop :=
  ∀ (g : X → ℂ) (f : ι → ℂ → ℂ), HolOn g (punctured H) →
    (∀ i, AnalyticOnNhd ℂ (f i) (closedBall 0 r)) →
    (∀ (i : ι) (z : ℂ), z ≠ 0 → ‖z‖ ≤ 1 →
      f i (r * z) = g ((H.hole i).map z) * (r * z)^d i) →
    ∀ J : ℝ, 0 ≤ J →
    (∀ i, ∀ n ≤ s i, ‖(taylor 0 (f i)).coeff n‖ ≤ J) →
    ∀ i, ∀ z ∈ closedBall 0 r, ‖f i z‖ ≤ Real.exp L * J

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
