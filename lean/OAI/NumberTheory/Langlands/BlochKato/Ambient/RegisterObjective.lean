module

public import OAI.NumberTheory.Langlands.BlochKato.Ambient.Stabilize
public import OAI.NumberTheory.Langlands.DegreesRestrict
import OAI.NumberTheory.Langlands.BlochKato.Ambient.Law.StableParallel
import Mathlib.Tactic.LinearCombination

/-!
# Objectives restricted to stabilized registers

A concise criterion that restriction along register evaluation
preserves not just values but also proximal outputs and envelopes.
By `ExactOn` we then also get e.g. equality of slopes and surplus.
The conditions are symmetry (including circuits) and a line bound:
values at symmetric points sum to at least a fixed constant.
Typically the values there are affine by heat identities.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Ambient

open ArithmeticIntersections.Packet Mark EN

variable {X : Type} [MetricSpace X] [Zero X] [MulAction Sym X] [MulAction Circuit X]

/-- Criterion on an objective. -/
structure Stable (M : Ambient X) (s : Set Wire) (f : Concave X) : Prop where
  sym (g : Sym) : (∀ w ∈ s, g • w = w) →
    ∀ x ∈ f.dom, g • x ∈ f.dom ∧ f (g • x) = f x
  circuit (c : Circuit) : Moves sᶜ c →
    ∀ x ∈ f.dom, c • x ∈ f.dom ∧ f (c • x) = f x
  mem (a) : M.line s a ∈ f.dom
  bound : ∃ B : ℝ, ∀ a, B ≤ f (M.line s a) + f (M.line s (-a))

variable [CAT0 X] [CompleteSpace X]
variable {M : Ambient X} {f : Concave X} {x : X} {t : ℝ} {s : Set Wire}

namespace Stable

variable (h : M.Stable s f) (hm : M.Law)
include h hm

theorem holds_prox (ht : 0 < t) (hx : Holds s x) : Holds s (f.prox t x) := by
  constructor
  · intro g hg
    have hp := h.sym g hg
    exact Concave.Carries.fixed_prox
      ⟨fun _ _ => (hm.dist_sym ..).le, fun _ hy => (hp _ hy).1, fun _ hy => (hp _ hy).2.ge⟩
      ht (hx.1 g hg)
  · intro c hc
    have hp := h.circuit c hc
    exact Concave.Carries.fixed_prox
      ⟨fun _ _ => (hm.dist_circuit ..).le, fun _ hy => (hp _ hy).1, fun _ hy => (hp _ hy).2.ge⟩
      ht (hx.2 c hc)

theorem parallel_prox (hs : IsReg s) (ht : 0 < t) (hx : M.Parallel s x) :
    M.Parallel s (f.prox t x) := by
  obtain ⟨B, hB⟩ := h.bound
  apply hm.parallel_of_sq_le hs hx (2*t * (2 * f (f.prox t x) - B))
  intro a
  linear_combination
    f.gap' ht x (h.mem a) + f.gap' ht x (h.mem (-a)) +
    2 * t * hB a + 2 * sq_nonneg (dist x (f.prox t x))

end Stable

namespace IsStabilization

variable {G : Geo finiteKit} {r : ∀ {A : Lab finiteKit}, Place A → State G A → X}
variable {A : Lab finiteKit} {p : Place A}

theorem exactOn (h : M.IsStabilization G r) (hm : M.Law)
    {g : Concave (State G A)} (hf : M.Stable p.wires f)
    (mem : ∀ x, x ∈ g.dom ↔ r p x ∈ f.dom)
    (eq : ∀ x ∈ g.dom, g x = f (r p x)) :
    g.ExactOn f (r p) :=
  Concave.exactOn_of_mem (Isometry.of_dist_eq (h.dist_eval p)) mem eq fun _ ht x =>
    h.surj A p _
      (hf.holds_prox hm ht (h.on _ x).2)
      (hf.parallel_prox hm (h.on _ x).1 ht (h.parallel _ x))

end IsStabilization
end OAI.NumberTheory.Langlands.BlochKato.Ambient
