module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords

/-!
# Phase-space formulas

For symbols on the Einstein cylinder in right-frame covector components.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix

variable {E F G : Type*}

/-- Positive homogeneity in the covector (away from zero). -/
def FrameHomog [SMul ℝ E] (m : ℝ) (a : ESU → V 4 → E) : Prop :=
  ∀ (q : ESU) (p : V 4), p ≠ 0 → ∀ r : ℝ, 0 < r → a q (r • p) = (r ^ m) • a q p

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [HMul E F G] [AddCommGroup G] [SMul ℝ G]

/-- Poisson bracket in the frame. Products (e.g. of matrices) always multiply
the first argument onto the second. The sign gives `{p₀,t} = 1`. The last sum uses
the commutator of right-invariant fields. -/
def poisson (a : ESU → V 4 → E) (b : ESU → V 4 → F) (q : ESU) (p : V 4) : G :=
  (∑ i : Fin 4, (pd i (a q) p * Ederiv i (fun x => b x p) q -
                 Ederiv i (fun x => a x p) q * pd i (b q) p)) +
    ∑ i : Fin 3, ∑ j : Fin 3,
      (-2 * (space p ⬝ᵥ cross3 (Pi.single i 1) (Pi.single j 1))) •
        (pd i.succ (a q) p * pd j.succ (b q) p)

/-- Spatial counterpart of `poisson`. -/
def spatialPoisson (a : S3 → V 3 → E) (b : S3 → V 3 → F) (q : S3) (p : V 3) : G :=
  (∑ i : Fin 3, (pd i (a q) p * Qderiv i (fun x => b x p) q -
                 Qderiv i (fun x => a x p) q * pd i (b q) p)) +
    ∑ i : Fin 3, ∑ j : Fin 3,
      (-2 * (p ⬝ᵥ cross3 (Pi.single i 1) (Pi.single j 1))) •
        (pd i (a q) p * pd j (b q) p)

attribute [irreducible] poisson spatialPoisson

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
