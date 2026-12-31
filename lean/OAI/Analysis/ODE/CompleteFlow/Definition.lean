module

public import Mathlib.Analysis.ODE.Basic
public import OAI.Analysis.Calculus.JetBounds.Definition
public import OAI.Analysis.Calculus.JointSpatial.Calculus

/-!
# Particle flow and complete velocity fields
-/

open OAI.Analysis.Calculus.JointSpatial

namespace OAI.Analysis.ODE

@[expose] public noncomputable section

namespace CompleteFlow

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The particle flow of the velocity `v` from time `s` to `t` (forward or backward).
Unspecified if no trajectory exists; we only use it under well-posedness assumptions. -/
def flow (v : ℝ → E → E) (s t : ℝ) (x : E) : E :=
  Classical.epsilon (fun γ => IsIntegralCurveOn γ v (uIcc s t) ∧ γ s = x) t

lemma flow_spec {v : ℝ → E → E} {s t : ℝ} {x : E}
    (h : ∃ γ, IsIntegralCurveOn γ v (uIcc s t) ∧ γ s = x) :
    ∃ γ, IsIntegralCurveOn γ v (uIcc s t) ∧ γ s = x ∧ γ t = flow v s t x :=
  ⟨_, (Classical.epsilon_spec h).1, (Classical.epsilon_spec h).2, rfl⟩

@[simp] lemma flow_self (v : ℝ → E → E) (s : ℝ) : flow v s s = id := by
  ext x
  have hc : IsIntegralCurveOn (fun _ => x) v (uIcc s s) := by
    simp [IsIntegralCurveOn]
    exact HasFDerivWithinAt.singleton
  obtain ⟨γ, _, hx, hy⟩ := flow_spec ⟨_, hc, rfl⟩
  exact hy.symm.trans hx

lemma flow_self_apply (v : ℝ → E → E) (s : ℝ) (x : E) : flow v s s x = x :=
  congrFun (flow_self v s) x

/-- Complete velocity, of spatial class C^k, on an interval `I`.

Typically proved via a bound on growth of the field (`ODE.CompleteFlow.CompleteVelocity.of_growth`).
The interval may be open/closed/unbounded/etc.
-/
structure CompleteVelocity (k : ℕ∞ω) (v : ℝ → E → E) (I : Set ℝ) : Prop where
  one : 1 ≤ k
  order : k ≤ ∞
  ord : I.OrdConnected
  cx : SpatialContDiffOn k v (I ×ˢ univ)
  complete : ∀ ⦃s t⦄, s ∈ I → t ∈ I → ∀ x : E,
    ∃ γ, IsIntegralCurveOn γ v (uIcc s t) ∧ γ s = x

end CompleteFlow

end

end OAI.Analysis.ODE
