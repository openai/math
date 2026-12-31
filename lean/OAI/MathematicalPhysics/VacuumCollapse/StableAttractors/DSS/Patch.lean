module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic

/-!
# Dyadic annulus conventions

`Prop`s and functions only. Deliberately small imports; construction of
the cutoffs (and main API for `Per`, `loc`, `glue`) in `Core`, Sobolev
definitions in `Basic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false

@[expose] public section
noncomputable section

variable {d : ℕ} {E : Type}

/-- Pullback from scale i. -/
def patch (i : ℤ) (f : X d → E) (x : X d) : E :=
  f ((2 : ℝ) ^ i • x)

/-- Discrete scaling symmetry. -/
def Per (k : ℕ) (f : X d → E) : Prop :=
  ∀ x, f ((2 : ℝ) ^ k • x) = f x

structure RadCutoff (φ : ℝ → ℝ) (a b : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  range (x : ℝ) : φ x ∈ Icc 0 1
  supp : tsupport φ ⊆ Ioo a b

structure RadPartition (φ : ℝ → ℝ) : Prop extends RadCutoff φ (1/2) 2 where
  sum (x : ℝ) : 0 < x → ∑' i : ℤ, (φ (2 ^ i * x))^2 = 1

def χRad : ℝ → ℝ := Classical.epsilon RadPartition

def χBigRad : ℝ → ℝ := Classical.epsilon fun φ =>
  RadCutoff φ (1/4) 3 ∧ ∀ x ∈ Icc (1/3) (5/2), ∀ᶠ y in 𝓝 x, φ y = 1

/-- Dyadic partition of unity by squares. -/
def χ (x : X d) : ℝ := χRad (len x)

/-- Larger cutoff equal to one near `{1/2 ≤ len ≤ 2}`. -/
def χBig (x : X d) : ℝ := χBigRad (len x)

/-- A localization window is smooth supported away from zero, inside
the standard torus cube. -/
structure Window (φ : X d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  supp : tsupport φ ⊆ {x | ‖x‖ < Real.pi ∧ x ≠ 0}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Read a field on an annulus as a field on the torus. -/
def loc (φ : X d → ℝ) (i : ℤ) (f : X d → E) : X d → E :=
  Torus.roll fun x => φ x • patch i f x

/-- Glue fields at scales. -/
def glue (φ : X d → ℝ) (f : ℤ → X d → E) (x : X d) : E :=
  ∑' i : ℤ, patch (-i) φ x • patch (-i) (f i) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS
