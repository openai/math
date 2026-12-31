module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Shears/marks: condition on old widths

We use a linearly-sized list of shears (see `Shears` proof). In the width
bounds we assume a minimizing shear has been applied and heavy marks set.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Estimate

abbrev Bits2 (n : ℕ) := Fin n → ZMod 2
abbrev Tests (k l : ℕ) := Fin (4 * 2^k * (k+l+1))

variable {k l : ℕ}

/-- Characterization used to choose a list of test shears: for each input,
on average the square-sums are controlled, after centering. -/
def ShearSpec (s : Tests k l → (Bits2 k →+ Bits2 l)) : Prop :=
  ∀ x : Bits2 k → Bits2 l → ℝ,
    let μ := (∑ c, ∑ t, x c t) / (2^l)
    ∑ i, ∑ t, ((∑ c, x c (t + s i c)) - μ)^2 ≤
      Fintype.card (Tests k l) * (2 * ∑ c, ∑ t, x c t ^ 2)

def shear (k l : ℕ) : Tests k l → (Bits2 k →+ Bits2 l) :=
  Classical.epsilon ShearSpec

variable {d : ℕ} {Z V : Type}

/-- Input array indexed by seat, slot, copy, surviving bit lane. -/
abbrev Raw (d k l : ℕ) (Z : Type) := Z → Fin d → Bits2 k → Bits2 l → ℕ

def shearScore [Fintype Z] (w : Raw d k l Z) (j : Tests k l) : ℕ :=
  ∑ z, ∑ i, ∑ t, (∑ c, w z i c (t + shear k l j c)) ^ 2

def heavy (h : ℝ) (w : Raw d k l Z) (z : Z) : Prop :=
  ∃ i, h * 2^k * 2^l ≤ ((∑ c, ∑ t, w z i c t : ℕ) : ℝ)

/-- Warm-up hypotheses on old widths `x` on vertices × slots × copies,
and vertex mark. We use a per-stage threshold `h` (a constant times the
round scale). -/
def Warm (h : ℝ) (mark : V → Bool) (x : V → Fin d → Bits2 k → ℕ) : Prop :=
  ∃ (l : ℕ) (Z : Type) (_ : Fintype Z) (e : Z × Bits2 l ≃ V)
    (w : Raw d k l Z) (j : Tests k l),
    (∀ j', shearScore w j ≤ shearScore w j') ∧
    (∀ z t i c, x (e (z,t)) i c = w z i c (t + shear k l j c)) ∧
    ∀ z t, mark (e (z,t)) = true ↔ heavy h w z

end OAI.Geometry.Langlands.EF.Shrink.Estimate
