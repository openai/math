module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastFleet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryChargeAPI

/-!
# Charge adjustment in reversal

Cf. ADb4. We normalize discrepancies relative to the natural variation
scales for the different knobs. We *include* the boost knob in the main
degree argument: our extra block of the degree map handles all charges.
The boost is realized by a small change of marking.

## Input

Here `q0` is the charge vector of the reference. `q` is the charge vector
of the launch solution as a function of all knobs. Both use the marking
before the boosts, time reset and reversal. We have independent control
of the compact charge components using just the first four extra knobs.

## Output

For the degree argument: a map into the extra knob space (4+6), close to
projection. At zeros, we get a small boost making all launch charges exact.

For propagation: an adjusted marking from this boost. We give the charge
identity on the initial cut and also describe a small displacement for
writing the early wall in these new coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Accord

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years Charge
open scoped ContDiff Real Matrix

variable [Request] [Design]

section
variable [Moment]

def width := m / √M

/-- Smallness required of boost knob. -/
def Small (w : Knob) : Prop :=
  ‖w‖ ≤ m / M ^ 3

abbrev ball [Dial] : Set Knobs := Metric.closedBall 0 1

/-- `r` is a slack parameter, to be taken small. -/
structure Responsive [Dial] (r : ℝ) (q0 : ChargeVec) (q : Knobs → ChargeVec) : Prop where
  lower : M ^ (0.1 : ℝ) ≤ r
  energy : |q0.1| ≤ 1
  gap : M * r ≤ |q0.1| - √(q0.2.1 ⬝ᵥ q0.2.1)
  tail : ‖q0.tail‖ ≤ M * r ^ 8
  raw : ∀ k ∈ ball, ‖q k - q0‖ ≤ width / r
  response : ∃ L : (ℝ × V 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
    ‖L.toContinuousLinearMap‖ ≤ 1 / r ∧
    ∀ k ∈ ball, ‖width⁻¹ • L (q k - q0).core - k.2.2.1‖ ≤ 1/10

/-- Inverse displacement suitable for exposing the early wall. -/
structure Displacement (C : ℝ) (β : cyl → cyl) (b : V 4 → V 4) : Prop where
  small (q : cyl) :
    jnorm (Request.k + 20) b (cylMap q) ≤ m ^ (0.01 : ℝ)
  smooth (q : cyl) : ContDiffAt ℝ ∞ b (cylMap q)
  sphere (q : cyl) :
    let p := cylMap q + b (cylMap q)
    sp p ⬝ᵥ sp p = 1
  cancel (q q' : cyl) : cylMap q' = cylMap q + b (cylMap q) → β (cylShift (-C) q') = q

/-- Adjustment of the marking (to be made *after* time reversal). `C` is the
center time: the nominal adjustment in absence of boosts is `cylShift C`. -/
structure Correct (g : Motion) (C : ℝ) (w : Knob) (β : cyl → cyl) : Prop where
  warp : ∃ z, IsWarp β z
  shift : w = 0 → β = cylShift C
  move : ∃ b, Displacement C β b
  exact_charge {S : Mfd 4} {W : Wall S} {D} : W.Good ∞ D →
    (∀ q : cyl, |q.1 - C| ≤ 2 → q ∈ W.dom D) →
    charges ((W.reverse.remark β).stress D) 0 = g.flip C (g.act w (charges (W.stress D) C))

def Tiny (C : ℝ) (β : cyl → cyl) (k : ℕ) : Prop :=
  ∀ q : cyl,
    let f := fun x =>
      let y := (cyl.chart q).symm x
      cylMap (β y) - cylMap y - tx C 0
    jnorm k f (cyl.chart q q) ≤ m / M ^ 4

end

class API [Scene] : Prop where
  tune {g : Motion} {R} (hg : g.Valid R) [Dial] :
    ∃ ε : ℝ, 0 < ε ∧
      Ev (∀ r ≤ ε, ∀ q0 q, Responsive r q0 q → ContinuousOn q ball →
        ∃ row : Knobs → Extra, ContinuousOn row ball ∧
          (∀ k ∈ ball, ‖row k - k.2.2‖ < 1) ∧
          ∀ k ∈ ball, row k = 0 → ∃ w, Small w ∧ g.act w (q k) = q0)
  warp {g : Motion} {R} (hg : g.Valid R) (C : Hy ℝ) (w : Hy Knob) :
    Ev (Small w) →
      ∃ β : Hy (cyl → cyl), Ev (Correct g C w β) ∧ ∀ k : ℕ, Ev (Tiny C β k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Accord
