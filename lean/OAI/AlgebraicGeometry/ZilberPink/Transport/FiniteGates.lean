module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.ThermalData
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.SlotGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ExpressionExpansion
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
Finite job gates contract for transport.
Imports and follows *Arithmetic estimates* §K formal interfaces extensively.
Credits throughout as there and project-wide.

One plan with a single seed color (plus anchors); a slot is at
the chosen band or the point band used for padding. One can supply
scores separately for each embedding, physical β-scale, and thermalData;
arithmetic recipes do not depend on these choices (branchAt can depend on β).
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds Seating DiagramBounds FourierGates Groups VolumeComparison
open OAI.AlgebraicGeometry.ZilberPink.Grid
open scoped Alphabet

abbrev PermutationBound (_ : Unit) (_ : ℕ) := Unit
abbrev JointEstimates (n : FI) (_ : Unit) := n.α

structure TestPlan where
  N : ℕ
  plan : Plan PermutationBound N

def TestPlan.Fits (p : TestPlan) (J : Region) : Prop :=
  ∀ z, (p.plan.bin z).r = J ∨ (p.plan.bin z).r = Region.point 0

/-- All arithmetic data for jobs of any form using the palette.
M is the required minimum format bound in setup and view. -/
structure Contract (n : FI) (p : TestPlan) (K : Type) [Field K] (k : ℝ) where
  η : ℝ
  branchAt : ℝ → PrescribedBranch K
  gates (r : ℕ) :
    (counter k (melodies k η) r).GateEvaluation (p.plan.inputsOf (JointEstimates n)) (Fleet Bool K)
  M : ℕ

namespace Contract

variable {n : FI} {p : TestPlan} {K : Type} [Field K] {k : ℝ}
  (c : Contract n p K k)

abbrev task (β : ℝ) {Y : Type} [Alphabet Y] [AddCommGroup Y]
    (d : SeedPreparation (p.plan.inputsOf (JointEstimates n)) Y) (q : Probe Y) (J t : ℝ) :=
  job (c.branchAt β) c.gates d q J t

/-- X is a budget in height units. -/
structure Paid [NumberField K] (β X : ℝ) : Prop where
  depth : (c.branchAt β).S true = k ^ β
  setup {Y : Type} [Alphabet Y] [AddCommGroup Y]
    (d : SeedPreparation (p.plan.inputsOf (JointEstimates n)) Y) (q : Probe Y) (J t : ℝ)
    (r N : ℕ) : c.M ≤ N →
    (c.task β d q J t r).Form k r N →
    (c.task β d q J t r).Setup k r N (c.M * X / k ^ β)

structure Lit (β : ℝ) (s : ThermalData k) (σ : K →+* ℂ) : Prop where
  view {Y : Type} [Alphabet Y] [AddCommGroup Y]
    (d : SeedPreparation (p.plan.inputsOf (JointEstimates n)) Y) (q : Probe Y) (J t : ℝ)
    (r N : ℕ) : c.M ≤ N → (c.task β d q J t r).View k r N s.c.pod σ
  thunder {Y : Type} [Alphabet Y] [AddCommGroup Y]
    (d : SeedPreparation (p.plan.inputsOf (JointEstimates n)) Y) (q : Probe Y) (J t : ℝ)
    (N : ℕ) : (∀ r, (c.task β d q J t r).Form k r N) →
    ScaledContinuity s.c (c.branchAt β) σ c.gates d q J t

structure Plays (β : ℝ) (s : ThermalData k) (σ : K →+* ℂ) (R : Region)
    (J T : ℝ) (t : unitInterval) (τ : ℝ)
    (song : Spin → BlockStates (JointEstimates n) PermutationBound s.c.fuel.A) : Prop where
  lit : c.Lit β s σ
  cold (θ) (R') : R' ≠ R →
    song θ () R' () = s.c.fuel.A.anchor _ 0
  tip (I : s.c.fuel.SynchronizedShift s.c.fuel.A) (z) :
    Tip I.season.L (slotFee (c.branchAt β) σ c.gates I song J T t z) 0 τ

end Contract
end OAI.AlgebraicGeometry.ZilberPink.Transport
