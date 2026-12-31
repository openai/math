module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Basic

/-!
# Gabor grid conveniences

Euclidean (compact, unperiodized) windows and through-frequency truncation.
Auxiliary systems (testing or reconstructing with modified windows).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid

set_option autoImplicit false

open MeasureTheory

open Torus
open scoped Real ComplexConjugate

variable {d : ℕ} (g : Grid d)

theorem N_pos (i) : 0 < g.N i := lt_of_lt_of_le (by decide) (g.four_le i)

instance (i) : NeZero (g.N i) := ⟨(g.N_pos i).ne'⟩

/-- Resolution vector. -/
def res : X d := fun i => (g.N i : ℝ)

/-- Box of radius `r` cell widths around `x`. `bump c` is supported
in the box around `center c` of radius 1. -/
def box (x : X d) (r : ℝ) : Set (X d) :=
  {y | ∀ i, (g.N i : ℝ) * |y i - x i| ≤ 2 * π * r}

/-- Unperiodized Gabor atom. -/
def euAtom (t : g.Idx) (x : X d) : ℂ :=
  wave (lat t.2) x * g.bump t.1 x

/-- Euclidean coefficient. -/
def euCoeff (t : g.Idx) (f : X d → ℂ) : ℂ :=
  cvol d • ∫ x, conj (g.euAtom t x) * f x

/-- Tiles through frequency `R`. See `mem_through`. -/
def through (R : ℝ) : Finset g.Idx := by
  classical
  let s : Set g.Idx := {t | len (lat t.2) ≤ R}
  exact if h : s.Finite then h.toFinset else ∅

/-- Analysis with an auxiliary window system. -/
def packWith (ψ : g.Cell → X d → ℂ) (u : D d) : g.Coeff :=
  fun t => mulD (conjD (fc (ψ t.1))) u t.2

/-- Synthesis with an auxiliary window system. -/
def unpackWith (ψ : g.Cell → X d → ℂ) (v : g.Coeff) : D d :=
  ∑ c, mulD (fc (ψ c)) (fun k => v (c, k))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid
