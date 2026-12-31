module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.BornBand
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FourthRadDiscrete

/-!
# Longitudinal inverse on a frequency strip

Cutoff data and a globally linear solver. See GalAPI for its validity
on admissible frequency strips. There it acts as a two-sided inverse
modulo negligible fields. It is approximated to arbitrary powers
by a geometric series around a multiple of the identity; no boundary
data at a finite generator endpoint are used.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

open Torus

/-- Frequency box for the longitudinal Galerkin cutoff. Center and
half widths; centered at zero except in t-frequency. -/
structure Gal where
  τ : ℝ
  u : ℝ
  t : ℝ
  y : ℝ
  deriving Inhabited

/-- Generator derivative with transverse drift β. -/
@[expose] def transport (β : Fin 2 → X 4 → ℝ) (f : X 4 → ℂ) : X 4 → ℂ :=
  pd 1 f + ∑ i, cx (β i) * pd i.succ.succ f

namespace Gal

variable {n : ℕ}

/-- Left-hand side of a longitudinal system. -/
@[expose] def op (β : Fin 2 → X 4 → ℝ) (A : Fin n → Fin n → X 4 → ℝ)
    (f : Fin n → X 4 → ℂ) (i : Fin n) : X 4 → ℂ :=
  transport β (f i) - ∑ j, cx (A i j) * f j

/-- Galerkin box as a set of lattice frequencies. -/
@[expose] def lattice (g : Gal) : Set (Z 4) :=
  {k | |lat k 0| ≤ g.u ∧ |lat k 1 - g.τ| ≤ g.t ∧
    ∀ i : Fin 2, |lat k i.succ.succ| ≤ g.y}

private def linOp (β : Fin 2 → X 4 → ℝ) (A : Fin n → Fin n → X 4 → ℝ) :
    Module.End ℂ (Fin n → X 4 → ℂ) :=
  let drift := ∑ i, LinearMap.mulLeft ℂ (cx (β i)) ∘ₗ pdOp i.succ.succ
  LinearMap.pi fun i =>
    ((pdOp 1 + drift) ∘ₗ LinearMap.proj i) -
    ∑ j, LinearMap.mulLeft ℂ (cx (A i j)) ∘ₗ LinearMap.proj j

private def proj (g : Gal) : Module.End ℂ (Fin n → X 4 → ℂ) :=
  LinearMap.pi fun i => project g.lattice ∘ₗ LinearMap.proj i

private def feedback (g : Gal) (β : Fin 2 → X 4 → ℝ)
    (A : Fin n → Fin n → X 4 → ℝ) : Module.End ℂ (Fin n → X 4 → ℂ) :=
  proj g ∘ₗ (LinearMap.id - (Complex.I * g.τ)⁻¹ • linOp β A) ∘ₗ proj g

private def seed (g : Gal) : Module.End ℂ (Fin n → X 4 → ℂ) :=
  (Complex.I * g.τ)⁻¹ • proj g

/-- Solver. With P the Fourier box projection, D the longitudinal system
operator (linear extension using Fourier differentiation), c = 1/(iτ),
solve `y = P(1 - cD)P y + cP f`. Output zero if not uniquely solvable
for arbitrary forcing in place of `cP f`. -/
def sol (g : Gal) (β : Fin 2 → X 4 → ℝ)
    (A : Fin n → Fin n → X 4 → ℝ) :
    (Fin n → X 4 → ℂ) →ₗ[ℂ] Fin n → X 4 → ℂ :=
  loop (g.feedback β A) ∘ₗ g.seed

/-- Scalar longitudinal inverse, without matrix coefficients. -/
@[expose] def inv (g : Gal) (β : Fin 2 → X 4 → ℝ) :
    (X 4 → ℂ) →ₗ[ℂ] X 4 → ℂ :=
  LinearMap.proj (0 : Fin 1) ∘ₗ g.sol β 0 ∘ₗ LinearMap.pi (fun _ => LinearMap.id)

variable (S : Strip)

/-- Cutoff admissibility, budgeting transverse growth with exponent b. -/
structure Fits (g : ℋ Gal) (b : ℝ) : Prop where
  center : Ev (g.τ = S.τ)
  pos : Ev (0 < g.u ∧ 0 < g.t ∧ 0 < g.y)
  u : ∃ a : ℝ, S.w < a ∧ S.K.Mag a g.u
  t : ∃ a : ℝ, S.m - S.d < a ∧ a < S.m ∧ S.K.Mag a g.t
  y : ∃ a : ℝ, S.q < a ∧ a - b < S.m ∧ S.K.Mag a g.y

/-- Admissibility of the drift. -/
structure Drift (b : ℝ) (β : ℋ (Fin 2 → X 4 → ℝ)) : Prop where
  mult (i : Fin 2) : S.Mult (cx (β i))
  sup (i : Fin 2) : S.K.SupT (-b) (cx (β i))

/-- Admissibility of the potential (subpower size). -/
structure Potential (A : ℋ (Fin n → Fin n → X 4 → ℝ)) : Prop where
  mult (i j : Fin n) : S.Mult (cx (A i j))
  sup (i j : Fin n) : S.K.SupT 0 (cx (A i j))

end Gal

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
