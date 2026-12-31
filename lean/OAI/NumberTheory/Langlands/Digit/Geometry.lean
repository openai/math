module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Geometry of digit lattices

Common language for
* individual fibers,
* physical shells (P1 §H1.4),
* ordinary ultralimiting shells (§ ordinary digit quotient).

Each is a space of **representatives** (raw submodules or families thereof).
We work directly with representatives and equality up to rank distance zero;
no quotient needed. All claims are on `valid` lattices.

Conventions: positive `delta` is multiplication by a positive-depth bracket,
a smaller submodule, i.e. *higher* cost/colength. Thus `gap x y` is the
length of `x mod y`, and vanishes for `x ≤ y`. The order on submodules is
literal inclusion; emitter order corresponds to gap zero, in reverse.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open MeasureTheory

/-- Data of a digit geometry. -/
structure Geometry (X : Type) where
  valid : X → Prop
  std : X
  gap : X → X → ℝ
  delta : ℝ → X → X
  mass : ℝ

namespace Geometry

variable {X : Type} (g : Geometry X)

/-- Colength (relative to the standard lattice). -/
def cost (x : X) : ℝ := g.gap g.std x - g.gap x g.std

/-- Rank distance. -/
def rank (x y : X) : ℝ := g.gap x y + g.gap y x

/-- Squared digit displacement. -/
def dSq (x y : X) : ℝ :=
  2 * ∫ t in Set.Ioi (0 : ℝ), g.gap (g.delta t x) y + g.gap (g.delta t y) x

/-- Between two standard shifts (up to gap zero). -/
structure Window (a b : ℝ) (x : X) : Prop where
  valid : g.valid x
  lo : g.gap x (g.delta a g.std) = 0
  hi : g.gap (g.delta b g.std) x = 0

/-- Clip to the literal interval whenever a ≤ b. -/
def clip [Lattice X] (a b : ℝ) (x : X) : X :=
  (x ⊔ g.delta b g.std) ⊓ g.delta a g.std

/-- Common laws on valid lattices. -/
class Laws [Lattice X] : Prop where
  valid_std : g.valid g.std
  valid_delta (t : ℝ) {x} : g.valid x → g.valid (g.delta t x)
  valid_sup {x y} : g.valid x → g.valid y → g.valid (x ⊔ y)
  valid_inf {x y} : g.valid x → g.valid y → g.valid (x ⊓ y)
  mass_nonneg : 0 ≤ g.mass
  gap_nonneg {x y} : g.valid x → g.valid y → 0 ≤ g.gap x y
  gap_of_le {x y} : g.valid x → g.valid y → x ≤ y → g.gap x y = 0
  gap_triangle {x y z} : g.valid x → g.valid y → g.valid z →
    g.gap x z ≤ g.gap x y + g.gap y z
  gap_sup {x y} : g.valid x → g.valid y → g.gap (x ⊔ y) y = g.gap x y
  gap_inf {x y} : g.valid x → g.valid y → g.gap x (x ⊓ y) = g.gap x y
  cost_sub {x y} : g.valid x → g.valid y → g.cost x - g.cost y = g.gap y x - g.gap x y
  delta_zero (x) : g.delta 0 x = x
  delta_antitone (x) : Antitone fun t => g.delta t x
  delta_delta_le (s t : ℝ) (x) : g.delta s (g.delta t x) ≤ g.delta (s + t) x
  delta_sup (t : ℝ) (x y) : g.delta t (x ⊔ y) = g.delta t x ⊔ g.delta t y
  delta_inf (t : ℝ) (x y) : g.delta t (x ⊓ y) = g.delta t x ⊓ g.delta t y
  gap_delta_delta (t : ℝ) {x y} : g.valid x → g.valid y →
    g.gap (g.delta t x) (g.delta t y) = g.gap x y
  cost_delta (t : ℝ) {x} : g.valid x → g.cost (g.delta t x) = g.cost x + t * g.mass
  exists_window {x} : g.valid x → ∃ a b, g.Window a b x

export Laws (valid_std valid_delta valid_sup valid_inf mass_nonneg gap_nonneg gap_of_le
  gap_triangle gap_sup gap_inf cost_sub delta_zero delta_antitone delta_delta_le delta_sup
  delta_inf gap_delta_delta cost_delta exists_window)

/-- Rank completeness in bounded windows. -/
def Complete : Prop :=
  ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ u : ℕ → X, (∀ n, g.Window a b (u n)) →
    (∀ ε > (0 : ℝ), ∃ N, ∀ m ≥ N, ∀ n ≥ N, g.rank (u m) (u n) ≤ ε) →
      ∃ x, g.Window a b x ∧
        Filter.Tendsto (fun n => g.rank (u n) x) Filter.atTop (nhds (0 : ℝ))

end Geometry

end OAI.NumberTheory.Langlands.Digit
