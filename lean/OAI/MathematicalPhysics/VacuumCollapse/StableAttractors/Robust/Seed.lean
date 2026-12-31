module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Coeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Pre-extension wave pair

A criterion on the original domain. Later we extend both operators to the
torus, preserving singular-wave hypotheses on their comparison (with
potential replaced). Then we can apply closed-domain estimates directly
and also pass to quotient estimates for the original domain.

Caution: this criterion doesn't give direct control on the perturbation of
the potential — only polynomial bounds there — and to get the high
estimates for the genuine equation we will also ask for an input energy
bound, see `Seed.polyWave`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Accelerate

open Wave Aug

variable {ι : Type} [Fintype ι]

/-- Ordinary conditions for the wave equation on this stage. -/
structure Shaped (s : Stage) (m : ℕ) (L : LinearEq ι) : Prop where
  reg : COn m L s.D
  periodic : Cyl.Periodic L s.L
  good : ∀ x ∈ s.D, (L x).p.Good
  barrier : ∀ x ∈ frontier s.D, Barrier s.D (L x).p.metric x

/-- Contrast without a spine factor at this point. -/
def Tame (K : Scale) (L : LinearEq ι) (a : ℋ (LinearEq ι)) (x : ℋ (X 4)) : Prop :=
  Pw K (replacePot a L x - L x, fderiv ℝ a.wp x - fderiv ℝ L.wp x)

/-- A wave pair with contrast (modulo potential), spine losses not
needed near the boundary. -/
structure Seed (K : Scale) (s : Stage) (L : LinearEq ι) (a : ℋ (LinearEq ι)) : Prop where
  valid : s.Valid
  ref : Shaped s 110 L
  ready : Ev (Shaped s 6 a)
  moderate (x : ℋ (X 4)) : Ev (x ∈ s.D) → CMod K 6 a x
  contrast : Contrast K s.D (replacePot a L) L
  boundary : ∀ z ∈ frontier s.D, ∀ x : ℋ (X 4), Ev (x ∈ s.D) → Cv x z → Tame K L a x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
