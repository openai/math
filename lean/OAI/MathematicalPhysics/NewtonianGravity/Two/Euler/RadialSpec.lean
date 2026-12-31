module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.ArmCutSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom.HGSpec

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

open Filter Real
open scoped Topology

namespace PFrame

/-- Choose step data using proximity to the radial hop.
For sufficiently small data there is a unique nearest candidate:
a continuation gives one very close to the target, and local
uniqueness excludes any competition. -/
def StepChoice (o : PFrame) (s : Side) (t H J : ℝ) (z : W) (y : W × Pair) : Prop :=
  let P (y : W × Pair) :=
    Hop o.m H (o.slice s 1 H (J, z)) (o.slice s (exp t) H (J, y.1)) y.2
  let refY : W × Pair := (0, Hom.radialFee s o.b 0 0 1 (exp t))
  P y ∧ ∀ y', P y' → dist y refY ≤ dist y' refY

variable (o : PFrame) (s : Side)

@[no_expose] def stepData (t H J : ℝ) (z : W) : W × Pair :=
  Classical.epsilon (o.StepChoice s t H J z)

theorem stepData_choice {t H J z} (h : ∃ y, o.StepChoice s t H J z y) :
    o.StepChoice s t H J z (o.stepData s t H J z) :=
  Classical.epsilon_spec h

/-- Step map. -/
def step (t H J : ℝ) (z : W) : W :=
  (o.stepData s t H J z).1

/-- Corresponding elapsed time and yaw. Time in normalized units. -/
def fee (t H J : ℝ) (z : W) : Pair :=
  (o.stepData s t H J z).2

/-- A regular step, including physical realization. -/
structure StepAt (t H J : ℝ) (z : W) : Prop where
  analytic : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ × W => o.step s x.1 x.2.1 x.2.2.1 x.2.2.2) (t, H, J, z)
  fee_analytic : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ × W => o.fee s x.1 x.2.1 x.2.2.1 x.2.2.2) (t, H, J, z)
  elapsed_pos : 0 < t → 0 < s.time (o.fee s t H J z).1
  elapsed_neg : t < 0 → s.time (o.fee s t H J z).1 < 0

  source {ρ h j} : 0 < ρ → H = h * ρ ^ 2 → J = j / ρ →
    o.On ρ h j z
  target {ρ h j} : 0 < ρ → H = h * ρ ^ 2 → J = j / ρ →
    o.On (ρ * exp t) h j (o.step s t H J z)
  hop {ρ h j} : 0 < ρ → H = h * ρ ^ 2 → J = j / ρ →
    Hop o.m h (o.slice s ρ h (j, z))
      (o.slice s (ρ * exp t) h (j, o.step s t H J z))
      (ρ ^ 3 * (o.fee s t H J z).1, (o.fee s t H J z).2)

  /- Identities near radial motion. -/
  step_zero : o.step s t H J 0 = 0
  fee_zero : o.fee s t H J 0 = Hom.radialFee s o.b H J 1 (exp t)
  zero_step : t = 0 → o.step s t H J z = z
  zero_fee : t = 0 → o.fee s t H J z = 0
  mirror : o.IsReal → o.step s t H (-J) z.mirror = (o.step s t H J z).mirror

end PFrame

/-- Radial-step theorem. -/
structure RadialSpec : Prop where
  regular {o : PFrame} : o.Good → ∀ s t,
    ∀ᶠ x : ℝ × ℝ × ℝ × W in 𝓝 (t, 0, 0, 0), o.StepAt s x.1 x.2.1 x.2.2.1 x.2.2.2

  linear {o : PFrame} : o.Good → ∀ s t z,
    Hom.Transport s o.b o.k₂ t z.1 (fderiv ℝ (o.step s t 0 0) 0 z).1 ∧
    Hom.Transport s o.b o.k₁ t z.2 (fderiv ℝ (o.step s t 0 0) 0 z).2

  /-- On the arm, a step exactly implements radial transport. -/
  step_arm {m : Wedge} : m.Pos → ∀ s t₀,
    ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (t₀, 0, 0),
      let t := x.1
      let H := x.2.1
      let B := x.2.2
      m.frame.step s t H 0 (armCuts.arm s m H B) =
        armCuts.arm s m (H * exp (2 * t)) (B * exp ((m.p - 1) * t))

lemma RadialSpec.at_zero (r : RadialSpec) {o : PFrame} (ho : o.Good) (s t) :
    o.StepAt s t 0 0 0 :=
  (r.regular ho s t).self_of_nhds

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
