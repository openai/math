module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import OAI.NumberTheory.Langlands.CAT0Defs

/-!
# Interpolated cubes

This API packages a Hilbert–Schmidt estimate as an inequality for face differences
on boxes built from finitely many vertices. In particular we can take limits without
differentiating limit maps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS

variable {X : Type*} [PseudoMetricSpace X]

/-- A configuration of vertices. -/
abbrev Box (n : ℕ) (X : Type*) := (Fin n → Bool) → X

namespace Box

variable {n : ℕ}

/-- Interpolate vertices geodesically, in decreasing order of coordinates;
the parameter is automatically clamped. -/
def eval : ∀ {n}, Box n X → (Fin n → ℝ) → X
  | 0, v, _ => v (fun i => i.elim0)
  | _+1, v, p => interp
      (eval (fun a => v (Fin.cons false a)) (fun i => p i.succ))
      (eval (fun a => v (Fin.cons true a)) (fun i => p i.succ)) (p 0)

/-- Edge lengths at most s. -/
def Edges (v : Box n X) (s : ℝ) : Prop :=
  ∀ a i, dist (v (Function.update a i false)) (v (Function.update a i true)) ≤ s

end Box

variable {n : ℕ}

def InCube (p : Fin n → ℝ) : Prop := ∀ i, p i ∈ Set.Icc (0:ℝ) 1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared face-width bound. `Surplus x e` means an upper bound `e` is available
for the *half* squared Hilbert–Schmidt norm at `x`. (Here we impose it in
a neighborhood of the interpolated image; the upstream arguments give
classical differential bounds almost everywhere in finite chambers.)

We require this inequality only on cubes whose vertices belong to a dense set.
It specifies the stage input we need from SW X7 to pass to X8; unlike a bound
on mere Lipschitz constants it is sensitive to the energy of *all* directions. -/
def BoxEnergy (simple : Set X) (W : X → H) (Surplus : X → ℝ → Prop) : Prop :=
  ∀ {n} (v : Box n X) (L : H →ₗ[ℝ] Fin n → ℝ) (s e : ℝ) (c : Fin n → ℝ),
  (∀ a, v a ∈ simple) →
  (∀ z, ∑ i, L z i ^ 2 ≤ ‖z‖ ^ 2) →
  0 ≤ s → v.Edges s →
  (∃ ε > 0, ∀ p, InCube p → ∀ x, dist x (v.eval p) < ε → Surplus x e) →
  (∀ i, 0 ≤ c i) →
  (∀ i, c i ≠ 0 → ∀ p, InCube p →
    c i ≤ L (W (v.eval (Function.update p i 1)) - W (v.eval (Function.update p i 0))) i) →
  ∑ i, c i ^ 2 ≤ s ^ 2 * (2 * e)

end OAI.NumberTheory.Langlands.BlochKato.HS
