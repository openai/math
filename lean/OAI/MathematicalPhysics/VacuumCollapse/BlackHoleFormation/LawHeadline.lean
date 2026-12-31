module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line.ExactFeatures
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourcePayoff
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Experiment.Experiment

/-!
# Measurement laws

Used in all the experiments, at fixed background.

* On **every** line, the sharp threshold, pairing, crossing and peak statements
  with two-sided estimates; the exponent laws.
* On the horizontal disk of lines and also on a moving disk holding the contact
  threshold fixed: contact address variation, common area law (including joint
  Brownian fluctuations), residual exceptions and full interval spectrum.

In the headline coordinate construction (Theorems VI.A–B) we use the horizontal
disk. The moving disk is important for the comparison at fixed threshold in §1.4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section
open SmoothBranching
open Set

namespace Law

/-- Pullback to a disk. -/
def Slice (p : Parameters) (a : ℝ) (l : V 3 → Line) (D : Set Plane) (i : Plane → V 3) : Prop :=
  Address D (fun y => (l (i y)).z) ∧
  OnDisk p D a (fun y => (l (i y)).B) (fun y => (l (i y)).peak)

/-- Measurement laws with lines `l`, log-curvature per period `a`. -/
structure Measures (e : Experiment) (p : Parameters) (low : ℝ) (U : Set (V 3))
    (l : V 3 → Line) (a : ℝ) : Prop where
  supercritical : 2 < p.γ
  common : ∃ c ρ b, ∀ y ∈ U, (l y).c = c ∧ (l y).ρ = ρ ∧ (l y).beacon = b
  period : ∀ y ∈ U, (l y).γ = p.γ ∧ 4 * (l y).L = a
  experiment : ∀ y ∈ U, (l y).s = fun h => e.sol (e.C y + h, y)
  features : ∀ y ∈ U, (l y).Features (low - e.C y) (1 - e.C y)
  segment : ∀ y ∈ U, OnSegment p.γ a (l y).B (l y).peak
  horizontal : ∀ D : Set Plane, IsOpen D → D.Nonempty → MapsTo (tx 0) D U → Slice p a l D (tx 0)
  level : ∃ r > 0, ∃ g : Plane → ℝ,
    let D := Metric.ball 0 r
    let i y := tx (g y) y
    ContDiffOn ℝ 1 g D ∧ g 0 = 0 ∧ MapsTo i D U ∧ (∀ y ∈ D, e.C (i y) = e.C 0) ∧
    Slice p a l D i

end Law

/-- Measurement laws at fixed background. -/
def Experiment.Law (e : Experiment) (p : Law.Parameters) (low : ℝ) (U : Set (V 3)) : Prop :=
  ∃ l a, Law.Measures e p low U l a

/-- Law parameters computed from the core package. Used in assembly. -/
noncomputable def Law.Payoff.parameters (w : Law.Payoff) : Law.Parameters :=
  let a := 4 * (w.ρ * w.T)
  let r := a / w.drift
  ⟨4 * w.ρ / w.decay, r, r * (w.τ / √w.drift), w.P.reciprocal a⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
