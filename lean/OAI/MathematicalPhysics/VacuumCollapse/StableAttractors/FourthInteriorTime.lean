module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthInteriorPrefix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorState

/-!
# Weights, prefixes and changes of weight in the interior problem

The power inversion proof uses persistence of nontrivial kernels under
negligible changes of an exponential weight parameter. This eventually
lets us use all the estimates at zero parameter and still have uniqueness
and even causality. A separate part of the proof cuts off far in the past.
For both purposes we use a function of time essentially constant on the
local scale in powers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace View

variable {K : Scale}

/-- Prefix using the given time stamps. -/
def stampThrough (d : View K ℤ) (s : ℋ (ℤ → ℝ)) (b : ℋ ℝ) : View K ℤ :=
  d.restrict (fun i => Ev (s i ≤ b))

end View

namespace Ep

/-- Growth rate exponent. -/
structure Weight (γ : ℋ ℝ) : Prop where
  nonneg : Ev (0 ≤ γ)
  bounded : ∃ A : ℝ, Ev (γ ≤ A)

lemma Weight.zero : Weight 0 := ⟨Ev.all le_rfl, 0, Ev.all le_rfl⟩

/-- Unrestricted spatial-temporal view with specified weight. -/
def globalV (γ : ℋ ℝ) : View K (X 4) :=
  (View.all ..).growth γ

lemma globalV.zero : globalV 0 = View.all K (X 4) := by
  simp only [globalV, View.growth, zero_mul, Real.exp_zero]
  rfl

/-- Locally constant (in powers, with weights) modulator for change δ in
exponential weight. -/
structure Modulator (δ : ℋ ℝ) (m : ℋ (ℝ → ℝ)) : Prop where
  cap : (globalV δ).Cap 0 (fun x => m (x 0))
  near (t : ℋ ℝ) (C : ℝ) :
    ((globalV δ).restrict (fun x => Ev (|x 0 - t| ≤ C * Real.log K.val))).Null
      (fun x => m (x 0) - m t)

variable [Epoch]

/-- Epoch-indexed view with specified weight. Always based on the epoch mark. -/
def streamV (γ : ℋ ℝ) : View K ℤ :=
  (View.all ..).weigh (fun i => Real.exp (γ * mark i))

lemma streamV.zero : streamV 0 = View.all K ℤ := by
  simp only [streamV, zero_mul, Real.exp_zero]
  rfl

def modField {E : Type} [SMul ℝ E] (m : ℝ → ℝ) (u : X 4 → E) (x : X 4) :=
  m (x 0) • u x

def modStream {E : Type} [SMul ℝ E] (m : ℝ → ℝ) (u : ℤ → E) (i : ℤ) :=
  m (mark i) • u i

/-- Multiply all components by m (evaluated at epoch mark on streams). -/
def modState {ι : Type} (m : ℝ → ℝ) (u : State ι) : State ι :=
  (modField m u.h, modStream m u.F, modStream m u.M)

end Ep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
