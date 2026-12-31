module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Node
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Local energy estimates near a node: operator definitions

Following [V] L4.4. Auxiliary operators with either the full wave principal
part or its slower counterpart. See `NodeEst` for the estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Accelerate

open MeasureTheory
open scoped ContDiff

/-- Unnormalized wave principal matrix field in local coordinates (radar). -/
abbrev Princip := X 4 → Fin 4 → Fin 4 → ℝ

/-- Flat principal part. -/
def flat (i j : Fin 4) : ℝ :=
  if i = j then if i = 0 then 1 else -1 else 0

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Principal part as a differential operator. -/
def principal (G : Princip) (u : X 4 → E) (x : X 4) : E :=
  ∑ i, ∑ j, G x i j • pds [i, j] u x

/-- As a divergence-form operator. -/
def divPrincipal (G : Princip) (u : X 4 → E) (x : X 4) : E :=
  ∑ i, ∑ j, pd i (fun y => G y i j • pd j u y) x

/-- Time cutoff, equal to one through `b` and zero from `b+1`. -/
def stop (b : ℝ) (u : X 4 → E) (x : X 4) : E :=
  Real.smoothTransition (b + 1 - x 0) • u x

structure FlatLike (G : Princip) : Prop where
  smooth : ContDiff ℝ ∞ G
  symm (x : X 4) (i j : Fin 4) : G x i j = G x j i
  close (x : X 4) : ‖G x - flat‖ ≤ 1 / 100

structure GoodG (K : Scale) (G : ℋ Princip) : Prop where
  basic : Ev (FlatLike G)
  bounds : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℋ (X 4),
    ordinary.Dom (G x - flat) (R K.val x + K.val ^ (-δ)) ∧
    ∀ i : Fin 4, ordinary.Dom (pd i G x) (1 + K.val ^ (-δ) / R K.val x)

/-- Differential inequality through `b`. -/
def WaveBound [Norm F] (K : Scale) (G : ℋ Princip)
    (u : ℋ (X 4 → E)) (f : ℋ (X 4 → F)) (b : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℋ (X 4), Ev (x 0 ≤ b) →
    ordinary.Dom (principal G u x)
      (‖f x‖ + (1 + K.val ^ (-δ) / R K.val x) *
        ((∑ i, ‖pd i u x‖) + ‖u x‖ / R K.val x))

abbrev Drift (ι : Type) := X 4 → Fin 4 → ι → ι → ℝ

variable {ι : Type} [Fintype ι]

/-- Model system with divergence-form principal part and first-order drift. -/
def Q (G : Princip) (c : Drift ι)
    (u : X 4 → ι → ℝ) (x : X 4) : ι → ℝ :=
  divPrincipal G u x + ∑ i, fun a => ∑ b, c x i a b * pd i u x b

structure GoodDrift (K : Scale) (c : ℋ (Drift ι)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ c)
  bounds (x : ℋ (X 4)) : ordinary.Dom (c x) 1
  deriv (i : Fin 4) (x : ℋ (X 4)) : ordinary.Dom (pd i c x) (R K.val x)⁻¹

def pair (f v : X 4 → ι → ℝ) : ℝ :=
  ∫ x, ∑ i, f x i * v x i

/-- Weak error test against weighted local energy, with sub-power slack. -/
def Weak (K : Scale) (f : ℋ (X 4 → ι → ℝ)) (r : ℋ ℝ) : Prop :=
  ∀ v : ℋ (X 4 → ι → ℝ), Ev (Cpt v) →
    K.g.Dom (pair f v) (r * Z K.val v)

/-- `u` compact, zero through `a`, equation through `b`. -/
structure Ret (G : Princip) (c : Drift ι) (a b : ℝ) (u f : X 4 → ι → ℝ) : Prop where
  cpt : Cpt u
  past : RP a u
  eqn (x : X 4) (hx : x 0 ≤ b) : Q G c u x = f x

/-- Support speed through and beyond stop time. -/
def Propagates [Zero F] (u f : X 4 → F) : Prop :=
  ∀ x, (∀ y, ‖x.tail - y.tail‖ ≤ 4 * (x 0 - y 0) → f y = 0) → u x = 0

/-- Choose a compact retarded solution through `b`, obeying `Propagates`,
when such exists and `f` has past cutoff. -/
def sol (G : Princip) (c : Drift ι) (b : ℝ) (f : X 4 → ι → ℝ) : X 4 → ι → ℝ :=
  Classical.epsilon fun u =>
    (∀ a, RP a f → Ret G c a b u f) ∧ Propagates u f

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
