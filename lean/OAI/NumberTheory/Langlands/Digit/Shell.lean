module

public import OAI.NumberTheory.Langlands.Digit.Fiber
public import OAI.NumberTheory.Langlands.StepFunctions

/-!
# Geometry over a shell (interval of log-frequencies)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands

open Filter MeasureTheory
open scoped Topology

variable (p : ℕ) [Fact p.Prime]
variable (M : Type) [AddCommGroup M] [Module (AinfC p) M]

/-- Families of fiber representatives indexed by log-frequency `u`
(the radius r is exp(-u)). -/
abbrev Shell := ℝ → Raw p M

variable {p M}

/-- Temperature shift. -/
def delta (h : ℝ) (U : Shell p M) : Shell p M :=
  fun u => shift (h * Real.exp (-u)) (U u)

/-- Literal temperature bounds on a shell. -/
def BetweenOn (h k : ℝ) (U : Shell p M) (a b : ℝ) : Prop :=
  ∀ ⦃u⦄, u ∈ Set.Ioc a b →
    Between (h * Real.exp (-u)) (k * Real.exp (-u)) (U u)

/-- Almost everywhere pointwise rank limit of step families.
Used as our measurability condition. -/
def ApproxOn (U : Shell p M) (a b : ℝ) : Prop :=
  ∃ V : ℕ → Shell p M, (∀ n, StepOn (V n) (Set.Ioc a b)) ∧
    (∀ n, ∀ u ∈ Set.Ioc a b, IsLat (V n u)) ∧
    ∀ᵐ u ∂volume.restrict (Set.Ioc a b),
      Tendsto (fun n => (fiber p M).rank (V n u) (U u)) atTop (𝓝 0)

/-- Valid representative on a shell. -/
structure IsShellOn (U : Shell p M) (a b : ℝ) : Prop where
  bounded : ∃ h k, BetweenOn h k U a b
  approx : ApproxOn U a b

/-- Valid representative on the canonical shell. -/
abbrev IsShell (U : Shell p M) := IsShellOn U (-logP p) 0

/-- Integrated directed gap, with weight corresponding to dr/r². -/
def gapOn (U V : Shell p M) (a b : ℝ) : ℝ :=
  ∫ u in Set.Ioc a b, Real.exp u * boxGap p (U u) (V u)

variable (p M)

/-- Geometry on a shell. -/
@[instance_reducible]
def shellOn (a b : ℝ) : Geometry (Shell p M) where
  valid U := IsShellOn U a b
  std _ := std p M
  delta := delta
  gap U V := gapOn U V a b
  mass := max (b - a) 0 * slope p M

/-- Geometry on the canonical shell. For a physical label D and `M := DA p D`,
this is physical geometry at rate one. -/
abbrev shell := shellOn p M (-logP p) 0

end OAI.NumberTheory.Langlands.Digit
