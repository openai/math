module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Globally smooth systems

We control the actual geometry only in a chamber. For evolution and
paralinearization we can regularize the reduced system in field-value
space, preserving global hyperbolicity (of the operator) with respect
to the given slicing. We will only need one such regularization for a
given problem, fixed even through the laser limit.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff

local notation "G" => Ten ℝ

def Safe (γ : ℕ) (q : G) : Prop :=
  (γ + 1 : ENNReal)⁻¹ < Metric.infEDist q {z | Reduced.Good z}ᶜ

def Ready (γ : ℕ) (K : Set (V 3)) (u : Ground G) : Prop :=
  ∀ t x, x ∈ K → Safe γ (u t x)

structure Clips (γ : ℕ) (f : G → G) : Prop where
  cd : ContDiff ℝ ∞ f
  good : ∀ q, Reduced.Good (f q)
  eq : ∀ q, Safe γ q → f q = q

def clipValue (γ : ℕ) : G → G := Classical.epsilon (Clips γ)

def clip (γ : ℕ) : Doctrine where
  form := {
    a := fun z => Reduced.psym (clipValue γ z.2)
    rhs := fun z => Reduced.form.rhs (z.1, clipValue γ z.2.1, z.2.2) }
  C z := Reduced.C (z.1, clipValue γ z.2.1, z.2.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
