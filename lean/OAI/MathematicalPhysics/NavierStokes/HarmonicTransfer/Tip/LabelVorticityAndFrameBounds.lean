module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Pose


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Shape

/-- On a marked cell this equals the **longer** length. -/
abbrev clip (s : Shape) (x : AsymptoticVector3) : ℝ := min (s.height x) 1

/-- Constraints on the frame displacement at rate `R`, where the
rate is scaled up near the guide planes. Size `A` through first order,
higher derivatives charged at the scaled rate. -/
structure Tame (s : Shape) (R A : ℝ) (y : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular y
  bound : ∀ x, ‖y x‖ ≤ A
  jet : ∀ x, JetBound {v | ‖v‖ ≤ s.clip x / R} (jacobianWithin univ y) x A

variable [Params]

/-- Vorticity constraints. Closed 2-form supported in the marked cells,
with conormal bound `A` and (except in caps) weak bound `B` for two
orders of transverse cancellation — both with additional radial factor `‖L x‖`. -/
structure Vort (s : Shape) (A B : ℝ) (ω : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular ω
  supp : ∀ ⦃x⦄, ¬s.mark x → ω x = 0
  div : ∀ x, cdiv univ ω x = 0
  co : ∀ ⦃x⦄, s.mark x → s.Co x ω (‖L x‖ * A)
  weak : ∀ ⦃x⦄, s.mark x → ¬s.cap x →
    Weak ((s.patch x).n 0) (ω ∘ pos x) (‖L x‖ * B)

/-- Main state plus error. The latter has smaller amplitude but we
ask for less cancellation. -/
def Splits (s : Shape) (ω : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∃ ω₀ ω₁, s.Vort (pe 1) (de (-1.99)) ω₀ ∧
    s.Vort (de (-0.25)) (de (-1.82)) ω₁ ∧ ω = ω₀ + ω₁

end Shape

namespace Step

/-- Label-to-space chart. `y` is just the displacement part
of our frame, `p` an imposed motion. -/
def chart (p y : AsymptoticVector3 → AsymptoticVector3) :
    AsymptoticVector3 → AsymptoticVector3 := p ∘ (id + y)

/-- Space vorticity corresponding to label vorticity, by pullback under
the coordinate inverse. -/
def vorticity (Φ ω : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  (jacobianWithin univ (Function.invFun Φ) x).adjugate *ᵥ ω (Function.invFun Φ x)

variable [Params]

/-- Pose and frame rates `r`, `R`. We need the latter high enough
to absorb costs both from the pose and from cutting off far fields,
and an upper bound to ensure room in the conormal budget. -/
structure Rates (r R : ℝ) : Prop where
  one_le : 1 ≤ r
  pose : r ≤ poseMax
  frame : R ≤ maxRate
  fromPose : r ^ 2 ≤ R
  fromFar : ‖farScale‖⁻¹ ^ 2 ≤ R

/-- Hypotheses on a single instantaneous chart in the solver. -/
structure Scene (s : Shape) (r R : ℝ) (p y : AsymptoticVector3 → AsymptoticVector3) : Prop where
  good : s.Good
  rates : Rates r R
  pose : Pose r p
  tame : s.Tame R (de (-1.66)) y

/-- Useful estimates on the resulting chart.
Besides a coarse global rate we retain H-scaled spatial caps,
and the orbit separation of the imposed pose. The chart itself need
not preserve volume; note the special determinant estimates. -/
structure Chart (s : Shape) (r R : ℝ) (Φ : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular Φ
  bijective : Function.Bijective Φ
  det_pos : ∀ x, 0 < (jacobianWithin univ Φ x).det
  det_unit : ∀ x, ‖(jacobianWithin univ Φ x).det‖ = 1
  coarse : ∀ x, JetBound {v | ‖v‖ ≤ de (-100)} (Φ - id) x (de 1)
  unit : ∀ x, ‖Φ x‖ ≤ 1 ↔ ‖x‖ ≤ 1
  jet : ∀ x, ‖x‖ ≤ 1 →
    JetBound {v | ‖v‖ ≤ s.clip x / R} (jacobianWithin univ Φ) x r
  detJet : ∀ x, ‖x‖ ≤ 1 →
    JetBound {v | ‖v‖ ≤ s.clip x / R} (fun y => (jacobianWithin univ Φ y).det) x 1
  lip : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖Φ x - Φ y‖ ≤ r * ‖x - y‖
  back : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ r * ‖Φ x - Φ y‖
  orbit : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∃ θ, ‖x - O2.rotate θ y‖ ≤ ‖Φ x - Φ y‖

end Step

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
