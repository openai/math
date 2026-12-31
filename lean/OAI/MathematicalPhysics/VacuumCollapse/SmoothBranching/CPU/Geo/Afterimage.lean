module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUPathsLensLike
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Chart

/-!
# The end of a partial passage

Coordinate estimates from Hb4 for an entry-cut to final box-point
passage (Cj3.3), and their use as a hypothesis on a system of samples
at a seam (for Cj3.4). Variables:

* `z = (u, y)` : entry label and transverse position.
* `q` : final unstable coordinate.
* `E` : size parameter for the transverse contraction
  (we allow a very small exponent loss on the estimates).
* `Ψ` : label mismatch at a junction, expressed in the entry coordinates.
  The previous passage has label `u + Ψ`.

Use near zero in the entry coordinates, and near some chosen `q₀` at
the final seam. The leading-order scalar `A(u)` can have small
derivative or large jets (`E`-scale losses allowed).

Samples include coordinates of strings ending beyond the seam.
A sample is within the required accuracy of the reference sheet
in these coordinates, or issues through a junction and passage
describable by the estimates. In the latter case samples with
sufficiently close final scalar share this passage description,
including the residuals for the junction stationarity equation.
This common-cut property helps deal with possible cancellations
within a cluster of strings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param Hb
open scoped FastInstances FastInstances.Normed

local notation "ly" => Budget.level YY

@[upar_def] def haze : Hy ℝ := ι / 1000

/-- Mixed data maps. -/
structure Flare where
  A : ℝ → ℝ
  δ : V 3 × Side → ℝ
  p : V 3 × Side → Side
  d : V 3 × Side → V 2
  deriving Inhabited

/-- Decay (including a lower bound for the slope). -/
structure Fades (E : Hy ℝ) (q₀ : Hy Side) (f : Hy Flare) : Prop where
  scalar (u : Hy ℝ) : u ≺[ly] 1 →
    JetAt ly 3 (E ^ (-haze)) f.A u ∧ E ^ haze ≲[ly] deriv f.A u
  chart (z : Hy (V 3)) (q : Hy Side) : ‖z‖ ≺[ly] 1 → ‖q - q₀‖ ≺[ly] 1 →
    JetAt ly 3 (E ^ (1 - haze)) f.δ (z, q) ∧
    JetAt ly 3 (E ^ (1 - haze)) f.p (z, q) ∧
    JetAt ly 3 (E ^ (1 - haze)) f.d (z, q) ∧
    E ^ (1 + haze) ≲[ly] ‖f.d (z, q)‖

/-- Consistent endpoint. -/
def Develops [Scale] (b : Hy ℝ) (f : Hy Flare) (w : Hy BP) (z : Hy (V 3)) : Prop :=
  w.1.1 - (f.A (z 0) + f.δ (z, w.2)) ≲[sub] hh ^ b ∧
    ‖w.1.2 - f.p (z, w.2)‖ ≲[sub] hh ^ b

def gear (Ψ : V 3 → ℝ) (z : V 3) := 1 + pd 0 Ψ z

/-- Traced junction. Either marked lens or full transverse rank. -/
structure Sprocket [Scale] (Ψ : Hy (V 3 → ℝ)) : Prop where
  jet (z : Hy (V 3)) : ‖z‖ ≺[ly] 1 → JetAt ly 5 1 Ψ z
  gear : 1 ≲[ly] gear Ψ 0
  shape :
    (∃ f : Hy Focus, ShapeOK f ∧ Ev (giant 1000 ≤ f.m) ∧ LensLike f Ψ) ∨
    (∀ y : Hy (V 2), ‖y‖ ≲[ly] ‖fderiv ℝ (gradY Ψ) 0 (tx 0 y)‖)

/-- Common-cut property on a set of samples. -/
def Negative [Scale] (b : Hy ℝ) (q₀ : Hy Side) (W : Hy BP → Prop) : Prop :=
  ∀ w : Hy BP, W w →
    ‖w.1.2‖ ≲[sub] hh ^ (b - 0.011) ∨
    ∃ (E : Hy ℝ) (f : Hy Flare) (Ψ : Hy (V 3 → ℝ)),
      Ev (hh ^ (b - 0.01) ≤ E) ∧ E ≺[ly] 1 ∧ Fades E q₀ f ∧ Sprocket Ψ ∧
      ∀ w' : Hy BP, W w' → w'.1.1 - w.1.1 ≲[ly] E ^ (0.001 : ℝ) →
        ∃ z : Hy (V 3), ‖z‖ ≺[ly] 1 ∧ Develops b f w' z ∧
          ‖gradY Ψ z - gear Ψ z • f.d (z, w'.2)‖ ≲[sub] hh ^ b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
