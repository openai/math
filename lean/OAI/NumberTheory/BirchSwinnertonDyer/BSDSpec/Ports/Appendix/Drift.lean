module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Costs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix

open CategoryTheory Limits Filter MeasureTheory TopologicalSpace BSDSpec Laurent
open Disk Exact
open scoped ENNReal Topology

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {X Y : B.C}

/-- Rescale coefficients to radius r. -/
def radial (a : ℕ → (X ⟶ Y)) (r : ℝ) (j : ℕ) := (r : ℂ)^j • a j

/-- Predicted radius at log lift radius t. -/
def inset (r : ℝ) (n : ℕ) (t : ℝ) := r * Real.exp (-t/n)

def driftCost (a : ℕ → (X ⟶ X)) (e : Y ≅ X) (r : ℝ) (n : ℕ) (t : ℝ) :=
  jetCost e (radial a r) n t / n

/-- The exponential-radii law, for identity plus the series on the unit disk,
at radius r (0 < r ≤ 1). J denotes the circle-mean increment.
Source ball specified by any isomorphism. -/
structure Drifting (a : ℕ → (X ⟶ X)) (e : Y ≅ X) (J : ℝ → ℝ) (r : ℝ) : Prop where
  exists_jet (n) : ∃ W, IsJet e (radial a r) n W
  finite : ∀ᶠ t in atTop, ∀ n, jetCost e (radial a r) n t ≠ ∞
  interior : r < 1 → ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    Tendsto (fun n => (driftCost a e r n (t n)).toReal - J (inset r n (t n))) atTop (𝓝 0)
  converging (t : ℕ → ℝ) (s : ℝ) :
    Tendsto t atTop atTop → Tendsto (fun n => inset r n (t n)) atTop (𝓝 s) →
    (s < 1 → Tendsto (fun n => driftCost a e r n (t n)) atTop (𝓝 (ENNReal.ofReal (J s)))) ∧
    (limsup (fun n => driftCost a e r n (t n)) atTop ≤ ENNReal.ofReal (J s)) ∧
    ∀ b, 0 < b → b < s →
      ENNReal.ofReal (J b) ≤ liminf (fun n => driftCost a e r n (t n)) atTop

variable (B)

/-- Jet cost formula (both interior and boundary versions).
Also, single expansions give expansions throughout the interior. -/
structure Drift : Prop where
  inside {X Y W : B.C} (a : ℕ → (X ⟶ Y)) (g : W ≅ X) (C : ℝ) (k : ℕ) :
    E9 a g C k →
    ∃ f : Entry X Y, Expanded f (Metric.ball 0 1) ∧
      (∀ z, ‖z‖ < 1 → f.val z = ∑' j, z^j • a j) ∧
      ∀ (r : ℝ) (hr : 0 < r), r < 1 → f.coeff ⟨0,r,hr.le⟩ = radial a r
  law {X Y W : B.C} (a : ℕ → (X ⟶ X)) (g : W ≅ X) (C : ℝ) (k : ℕ) :
    E9 a g C k → seriesDet a 0 ≠ ⊥ →
    ∀ (e : Y ≅ X) (r : ℝ), 0 < r → r ≤ 1 →
      0 ≤ increment (seriesDet a) 0 r ∧
      Drifting a e (increment (seriesDet a) 0) r

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix
