module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.Defs

/-!
# The interior vector-field argument: interface

The analytic estimate analogous to CLK W7, in the setting of generic
solutions on late expanding balls.

`LR.Estimate` is a parameterless interface (assembly convention). Its
content is bounds on a family of solutions under scale-invariant estimates
on the gauge and on initial and boundary collars. We use NSA notation, with
ordinary (not level-relative) big-O constants; thus e.g. a hypothesis at
all points includes uniformity as one moves in the relevant domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Topology Ultra PDE Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-! ### Coordinates and fields -/

def t (p : V 4) : ℝ := p 0

def n (p : V 4) : V 3 := (t p)⁻¹ • sp p

def Q (p : V 4) : ℝ := t p - (sp p ⬝ᵥ sp p) / t p

def θ (p : V 4) : ℝ := 1 - (n p ⬝ᵥ n p)

/-- Almost-null covector. -/
def η (p : V 4) : V 4 := tx (-1) (n p)

def L (p : V 4) : V 4 := tx 1 (n p)

/-- Cartesian deviation from Minkowski. -/
def dev (g : V 4 → Mat 4 4) (p : V 4) : Mat 4 4 := g p - eta 4

/-- Longitudinal inverse deviation. -/
def κ (g : V 4 → Mat 4 4) (p : V 4) : ℝ :=
  bil ((g p)⁻¹ - eta 4) (η p) (η p)

/-- Wave gauge. -/
def H (g : V 4 → Mat 4 4) (p : V 4) : V 4 :=
  Ein.gaugePrincipal (g p) (grad g p)

/-! ### Charts for conormal estimates -/

def den (p z : V 4) : ℝ :=
  Real.sqrt (θ p + ((n p + sp z) ⬝ᵥ (n p + sp z)))

def chart (p z : V 4) : V 4 :=
  let s := t p * (1 + t z)
  tx s ((s / den p z) • (n p + sp z))

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conormal jet bound, including regularity. -/
def J (k : ℕ) (a : Hy ℝ) (f : Hy (V 4 → E)) (p : Hy (V 4)) : Prop :=
  JetAt .base k a (fun z => f (chart p z)) 0

/-- Scale and boosts. -/
def field (i : Fin 4) (p : V 4) : V 4 :=
  Fin.cases p (fun j => tx (sp p j) (Pi.single j (t p))) i

def Z (i : Fin 4) (f : V 4 → E) (p : V 4) : E := fderiv ℝ f p (field i p)

def Zpow : List (Fin 4) → (V 4 → E) → V 4 → E
| [], f => f
| i :: l, f => Z i (Zpow l f)

end

/-! ### Bounds -/

def P (p : V 4) : ℝ := (t p) ^ (-0.95 : ℝ) * (Q p) ^ (-0.2 : ℝ)
def U (p : V 4) : ℝ := (t p) ^ (-0.44 : ℝ) * (Q p) ^ (0.3 : ℝ)

section

variable (g : Hy (V 4 → Mat 4 4)) (p : Hy (V 4))

structure GaugeBounds : Prop where
  gauge : J 60 ((t p) ^ (-1.25 : ℝ)) (H g) p
  gradGauge : J 60 ((t p) ^ (-2 : ℝ) * (Q p) ^ (-0.2 : ℝ)) (grad (H g)) p

structure InitialBounds : Prop where
  field : J 60 (t p)⁻¹ (dev g) p
  der : J 60 (t p * Q p)⁻¹ (grad g) p

structure CollarBounds : Prop where
  field : J 61 ((t p) ^ (-0.5 : ℝ)) (dev g) p
  der : J 60 (t p)⁻¹ (grad g) p
  long : J 60 ((t p) ^ (-1.2 : ℝ)) (κ g) p

/-- Selected output bounds; the last is in ordinary Cartesian coordinates. -/
structure Decay : Prop where
  field : J 55 (U p) (dev g) p
  der : J 55 (P p) (grad g) p
  long (i : Fin 4) : bil (pd i g p) (L p) (L p) ≲ (t p) ^ (-1.12 : ℝ)
  jet : jnorm 55 (dev g) p ≲ U p

end

def region (a b : ℝ) (p : V 4) : Prop :=
  t p ∈ Set.Icc a b ∧ rad (sp p) ≤ t p - 1

def vacuumAt (g : V 4 → Mat 4 4) (p : V 4) : Prop :=
  Coord.IsMetricAt 63 g p ∧ ∀ᶠ q in 𝓝 p, Coord.ricci g q = 0

structure Solution (a b : Hy ℝ) (g : Hy (V 4 → Mat 4 4)) : Prop where
  late : Near atTop a
  vacuum : Ev (∀ p, region a b p → vacuumAt g p)
  gauge {p : Hy (V 4)} : Ev (region a b p) → GaugeBounds g p
  initial {p : Hy (V 4)} : Ev (region a b p) → Ev (t p = a) → InitialBounds g p
  collar {p : Hy (V 4)} : Ev (region a b p) → Ev (t p - 2 ≤ rad (sp p)) → CollarBounds g p

class Estimate : Prop where
  decay {a b : Hy ℝ} {g : Hy (V 4 → Mat 4 4)} : Solution a b g →
    ∀ p : Hy (V 4), Ev (region a b p) → Decay g p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR
