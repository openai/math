module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell

/-!
# Data for comoving estimates

Using the geometry of `Shell`, package four tests and some of their target
quantities. For one aligned metric: `Input`, or `Pass` when not requiring
a regular witness at moderate depths. For two metrics and control of their
difference: `Pair`, resp. `Compare`. Here `s` in the difference test acts as
a relative gain: an estimate of size B on the two inputs comes with an
estimate of size sB on the difference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cyl

/-- Gain exponent on deep shells. -/
def shellGain (b : Rates) : ℝ := 0.4 * αs b 0

namespace Shell

variable {n : ℕ} (T : Shell n)

/-- Complete tests including regular witness g₀ (at any depth). -/
structure Input (l : ℕ) (g g₀ : ℋ (X n → GField)) : Prop where
  main : T.Main g₀
  precision : T.Precision l g g₀

/-- Difference test. -/
structure Pair (l : ℕ) (g g₀ h h₀ : ℋ (X n → GField)) (s : ℋ ℝ) : Prop where
  left : T.Input l g g₀
  right : T.Input l h h₀
  regular : T.Regular (T.c.N + 2) (g₀ - h₀) s
  fine : T.Fine l ((g - g₀) - (h - h₀)) (s * T.d ^ 2)

/-- Warm regime. -/
def Warm : Prop := T.G.Dom (1 : ℋ ℝ) T.d

/-- Tests without witness at warm depths. -/
structure Pass (l : ℕ) (g : ℋ (X n → GField)) : Prop where
  tame : T.Tame g T.y
  fine : T.Fine l g 1
  cold : ¬ T.Warm → ∃ g₀ : ℋ (X n → GField), T.Input l g g₀

structure Compare (l : ℕ) (g h : ℋ (X n → GField)) (s : ℋ ℝ) : Prop where
  left : T.Pass l g
  right : T.Pass l h
  fine : T.Fine l (g - h) s
  cold : ¬ T.Warm → ∃ g₀ h₀ : ℋ (X n → GField), T.Pair l g g₀ h h₀ s

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symbol in parameters × comoving event. -/
abbrev FieldSym (f : ℋ (X n → X 4 → E)) (s : ℋ ℝ) : Prop :=
  T.G.Sym T.k (Function.uncurry f) (T.p, T.x) T.costs s T.M.left

/-- Axis symbol, in parameters × time at cost T.R. -/
abbrev TimeSym (f : ℋ (X n → ℝ → E)) (s : ℋ ℝ) : Prop :=
  T.G.Sym T.k (Function.uncurry f) (T.p, T.x 0)
    (Sum.elim T.pc (fun _ ↦ T.R)) s T.M.left

/-- Test momentum in comoving. -/
structure Momentum (ξ : ℋ (X 3)) : Prop where
  neg : Ev (ξ 0 < 0)
  lower : T.G.Dom (1 : ℋ ℝ) (ξ 0)
  upper : T.G.Dom ξ 1

/-- Symbol in parameters × comoving (event, momentum), cost 1 in momentum. -/
abbrev PhaseSym (ξ : ℋ (X 3)) (f : ℋ (X n → X 4 × X 3 → E)) (s : ℋ ℝ) : Prop :=
  T.G.Sym T.k (Function.uncurry f) (T.p, T.x, ξ)
    (Sum.elim T.pc (Sum.elim T.cap 1)) s T.M.left

/-- Depth gain. -/
def gain : ℋ ℝ := T.d ^ shellGain T.b

/-- Actual Hamiltonian in comoving. -/
def ham (g : ℋ (X n → GField)) : ℋ (X n → X 4 × X 3 → ℝ) :=
  fun p z => Ray.ham (pullMetric T.map (g p) z.1) 0 z.2

/-- Hamiltonian phase dynamics in comoving. -/
def rhs (g : ℋ (X n → GField)) : ℋ (X n → X 4 × X 3 → Ray.Phase 3) :=
  fun p z => Ray.rhs (pullMetric T.map (g p)) 0 (z.1 0) (X.tail z.1, z.2)

end Shell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
