module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Action of contact Hamiltonians and spin on frame variations

Our sign: the adjoint is *minus* the derivative by the Hamiltonian
vector field (on the degree-one phase lift). We use this sign to write
ODEs in forward form; `Key.rate` is the diagonal of the action.

Definitions for [V] F1. Also used in EResolver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Cyl

/-- Vector field induced on contact coordinates. -/
def drift (h : Stage → ℝ) (u : Stage) : Stage :=
  let p := u.2
  let hp := fun i => pd (.inr i) h u
  let hv := pd (.inl 0) h u
  (X.cons (h u - p ⬝ᵥ hp) hp, fun i => hv * p i - pd (.inl i.succ) h u)

/-- Minus the contact bracket. -/
def bracket (h R : Stage → ℝ) (u : Stage) : ℝ :=
  pd (.inl 0) h u * R u - fderiv ℝ R u (drift h u)

/-- Spin component of minus the bracket. -/
def bracketSpin (h σ R η : Stage → ℝ) (u : Stage) : ℝ :=
  fderiv ℝ σ u (drift R u) - fderiv ℝ η u (drift h u)

/-- Momentum-ratio Hessian. -/
def pp (h : Stage → ℝ) (u : Stage) : Mat 2 :=
  fun i j => pd (.inr i) (pd (.inr j) h) u

variable {c : Config}

/-- Linear projection on the low coordinates. -/
def projectL : Frame c →L[ℝ] Low c :=
  LinearMap.toContinuousLinearMap {
    toFun := project
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Injection by zero on high coordinates. -/
def injectLowL : Low c →L[ℝ] Frame c :=
  LinearMap.toContinuousLinearMap {
    toFun := injectLow
    map_add' := by
      intro x y
      refine Prod.ext (funext fun i => ?_) rfl
      by_cases hi : i.low <;> simp [injectLow, hi]
    map_smul' := by
      intro x y
      refine Prod.ext (funext fun i => ?_) rfl
      by_cases hi : i.low <;> simp [injectLow, hi] }

/-- Induced action of the bracket. -/
def ad (c : Config) (h σ : Stage → ℝ) : Frame c →L[ℝ] Frame c :=
  fderiv ℝ (fun z : Frame c =>
    extract c (bracket h (write z.1)) (bracketSpin h σ (write z.1) (fun _ => z.2))) 0

/-- Induced action on just the low coordinates. -/
def adLow (c : Config) (h σ : Stage → ℝ) : Low c →L[ℝ] Low c :=
  projectL.comp ((ad c h σ).comp injectLowL)

/-- Hypothesis of closure. -/
structure Aligned (c : Config) (v : Rates) (h σ : Stage → ℝ) : Prop where
  read : extract c h σ = target c v
  reg : CAt ((c.N : ℕ∞) + 2) h pole
  spin : CAt 1 σ pole

/-- Action coefficient for a moving chart, at actual frame velocity. -/
def Frame.coeff (z : Frame c) (g : GField) (v : Rates) (t : ℝ) : Frame c →L[ℝ] Frame c :=
  let w := frameVel g v t z
  ad c (z.h w g t) (z.spin w g t)

/-- Variation from the metric at fixed frame and rates. -/
def Frame.drive (z : Frame c) (g dg : GField) (t : ℝ) : Frame c :=
  extract c
    (fun u => deriv (fun a : ℝ => z.h 0 (g + a • dg) t u) 0)
    (fun u => deriv (fun a : ℝ => z.spin 0 (g + a • dg) t u) 0)

/-- Full variation of frame velocity. -/
def linFrameVel (g dg : GField) (v dv : Rates) (t : ℝ) (z dz : Frame c) : Frame c :=
  deriv (fun a : ℝ => frameVel (g + a • dg) (v + a • dv) t (z + a • dz)) 0

/-- Raise an angular multiindex by one. -/
def AM.inc {n : ℕ} (a : AM n) (i : Fin 2) : AM (n+1) where
  l := a.l + if i = 0 then 1 else 0
  r := a.r + if i = 0 then 0 else 1
  bound := by have := a.bound; split <;> omega

/-- Frame coordinate indices; spin at `none`. -/
abbrev Row (c : Config) := Option (Key c)

namespace Row

def get {E : Type*} : Row c → ((Key c → E) × E) → E
  | none => Prod.snd
  | some k => fun x => x.1 k

def rate (v : Rates) : Row c → ℝ
  | none => 0
  | some k => k.rate v

/-- Triangular order. -/
def height : Row c → ℕ
  | none | some .vert => 4
  | some (.pure a) => 2 * a.deg
  | some (.angular _ a) => 2 * a.deg + 3

end Row

/-- Triangular properties used in the frame dynamics. The action is lower
triangular with prescribed diagonal, and blind to neutral directions.
Moreover we specify the sparse coupling needed for [V] H4 steering. -/
structure FrameMatrix (v : Rates) (P : Mat 2) (A : Frame c →L[ℝ] Frame c) : Prop where
  triangular : ∀ (r : Row c) x, (∀ s : Row c, s.height < r.height → s.get x = 0) →
    r.get (A x) = r.rate v * r.get x
  neutral : ∀ w, A (target c w) = 0
  low : ∀ x, project x = 0 → project (A x) = 0
  pure : ∀ a : AM (c.N + 1), a.deg ≤ c.N → ∀ x : Frame c,
    (∀ b : AM (c.N + 1), b.deg < a.deg → x.1 (.pure b) = 0) →
    (A x).1 (.pure a) = Key.rate v (c := c) (.pure a) * x.1 (.pure a)
  angular : ∀ i (a : AM c.N), a.deg < c.N → ∀ x : Frame c,
    (∀ b : AM (c.N + 1), b.deg ≤ a.deg → x.1 (.pure b) = 0) →
    (A x).1 (.angular i a) = Key.rate v (c := c) (.angular i a) * x.1 (.angular i a) -
      ∑ j : Fin 2, P i j * x.1 (.pure (a.inc j))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
