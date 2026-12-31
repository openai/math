module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Marked
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Mesh.Caliper

/-!
# Local sleeve engine credential

At sufficiently negative labels, attaches an enlargement/dressed
winch and a panel family at destination width. The calendar can use
these for all steps; `Marked.whirl` lets the mark pass through the
booster used by the next step.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep

namespace Auric.Inertial

variable [Probe.PricingAPI] {x y : Auric K S A U} (X : x.Inertial) (Y : y.Inertial)

structure Leads (d : ℕ) (R : Rigging) (w : Width) (t : ℚ) : Prop where
  warm : (∀ u, |X.fee w u| ≤ ((x.dial w).price I).mass u) →
    ∃ g : ℝ, 16 ≤ g ∧ ∀ η ε, 0 < η → 0 < ε → ∀ k, 0 < k →
      ∃ (p : Winch (X.davit w) (Y.davit w) t)
        (c : Cable d (x.dial w) (y.dial w)) (a : Bow (X.davit w).Act),
          p.Power R c η ε ∧ p.Fires c a η g k
  step {Z : Davit} (θ : Z.Act ⥤ (X.davit w).Act) (large : X.Boosted θ)
      (μ : Mesh) (small : μ.Thin) (s : ℚ) (earlier : s ≤ t - 1) :
    ∀ η ε, 0 < η → 0 < ε → ∀ k, 0 < k →
      ∃ (p : Winch (X.davit w) (Y.davit w) t)
        (c : Cable d (x.dial w) (y.dial w)) (P : ℕ → (X.davit w).Coef),
          p.Power R c η ε ∧ p.Serves μ k θ P ∧ p.Quiet μ P ∧
          Y.Marked μ t (p.cell P) ∧
          ∀ u, X.Marked μ s u → p.Finishes μ P u

/-- Take a sufficiently large grid spacing, so both directions can lead. -/
def LeadsOften (d : ℕ) (R : Rigging) : Prop :=
  ∃ T : ℚ, ∀ t ≤ T, ∀ w, X.Leads Y d R w t

end Auric.Inertial
