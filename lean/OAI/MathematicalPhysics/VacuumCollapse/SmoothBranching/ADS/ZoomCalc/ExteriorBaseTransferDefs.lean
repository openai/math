module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Tame representatives

Raw hypothesis accompanying `ModelsOn` when one wants calculus to
commute: at points reading the domain we require smoothness and derivatives
of moderate growth through every fixed order. These are separate from
**prices** (valuation bounds) or bandwidths. They let us interpret the
derivatives, including in equations, even before we estimate them.

The rate hypotheses `RateZ`, `BoxRateZ` are conveniences specifying
derivative bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra

variable [Zoom] {R S : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

section Tame

variable {A : Type} [Reps A R]

/-- `TameZ g U`: At points reading `U`, through every standard order, `g`
is smooth with derivatives of moderate growth. -/
def TameZ (g : Hy (R → S)) (U : Set A) : Prop :=
  ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy R⦄, Reads a x → ∀ n : ℕ,
    Ev (ContDiffAt ℝ n g x) ∧ Moderate ‖iteratedFDeriv ℝ n g x‖

/-- Smoothness estimate with amplitude price `p` and isotropic width price `r`. -/
def RateZ (g : Hy (R → S)) (U : Set A) (p r : ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy R⦄, Reads a x → ∀ n : ℕ,
    Ev (ContDiffAt ℝ n g x) ∧ ‖iteratedFDeriv ℝ n g x‖ ≲[thin] stepR (p - n*r)

variable {g : Hy (R → S)} {U V : Set A} {p r : ℝ}

theorem TameZ.mono (h : TameZ g U) (hVU : V ⊆ U) : TameZ g V :=
  fun _ ha => h (hVU ha)

theorem RateZ.mono (h : RateZ g U p r) (hVU : V ⊆ U) : RateZ g V p r :=
  fun _ ha => h (hVU ha)

theorem RateZ.tame (h : RateZ g U p r) : TameZ g U :=
  fun _ ha _ hx n => ⟨(h ha hx n).1, Moderate.of_thin (h ha hx n).2⟩

theorem RateZ.weaken {q s : ℝ} (h : RateZ g U p r) (hp : q ≤ p) (hr : r ≤ s) :
    RateZ g U q s :=
  fun _ ha _ hx n =>
    ⟨(h ha hx n).1, (h ha hx n).2.trans (stepR_thin_iff.mpr
      (sub_le_sub hp (mul_le_mul_of_nonneg_left hr n.cast_nonneg)))⟩

variable {a : A} {x : Hy R}

theorem TameZ.value (h : TameZ g U) (ha : a ∈ U) (hx : Reads a x) :
    Moderate ‖g x‖ := by
  simpa only [norm_iteratedFDeriv_zero] using (h ha hx 0).2

theorem TameZ.first (h : TameZ g U) (ha : a ∈ U) (hx : Reads a x) :
    Moderate ‖fderiv ℝ g x‖ := by
  simpa only [norm_iteratedFDeriv_one] using (h ha hx 1).2

theorem TameZ.differentiable (h : TameZ g U) (ha : a ∈ U) (hx : Reads a x) :
    Ev (DifferentiableAt ℝ g x) :=
  (h ha hx 1).1.mono fun cd => cd.differentiableAt (by rw [Nat.cast_one]; exact one_ne_zero)

theorem RateZ.value (h : RateZ g U p r) (ha : a ∈ U) (hx : Reads a x) :
    ‖g x‖ ≲[thin] stepR p := by
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, zero_mul, sub_zero] using (h ha hx 0).2

theorem RateZ.first (h : RateZ g U p r) (ha : a ∈ U) (hx : Reads a x) :
    ‖fderiv ℝ g x‖ ≲[thin] stepR (p-r) := by
  simpa only [norm_iteratedFDeriv_one, Nat.cast_one, one_mul] using (h ha hx 1).2

end Tame

variable {ι : Type} [Fintype ι]

/-- Smoothness estimate on an array domain with anisotropic width prices.

The vector test uses raw norm bounds in each coordinate.
-/
def BoxRateZ (g : Hy ((ι → ℝ) → S)) (U : Set (ι → K)) (p : ℝ) (r : ι → ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy (ι → ℝ)⦄, Reads a x → ∀ n : ℕ,
    Ev (ContDiffAt ℝ n g x) ∧
    ∀ v : Hy (Fin n → ι → ℝ), (∀ j i, v j i ≲[thin] stepR (r i)) →
      ‖iteratedFDeriv ℝ n g x v‖ ≲[thin] stepR p

variable {g : Hy ((ι → ℝ) → S)} {U V : Set (ι → K)} {p : ℝ} {r : ι → ℝ}

theorem BoxRateZ.mono (h : BoxRateZ g U p r) (hVU : V ⊆ U) : BoxRateZ g V p r :=
  fun _ ha => h (hVU ha)

theorem BoxRateZ.weaken {q : ℝ} {s : ι → ℝ} (h : BoxRateZ g U p r) (hp : q ≤ p)
    (hr : r ≤ s) : BoxRateZ g U q s := by
  intro _ ha _ hx n
  refine ⟨(h ha hx n).1, fun v hv => ?_⟩
  exact ((h ha hx n).2 v (fun j i =>
    (hv j i).trans (stepR_thin_iff.mpr (hr i)))).trans (stepR_thin_iff.mpr hp)

theorem BoxRateZ.value (h : BoxRateZ g U p r) {a} (ha : a ∈ U)
    {x : Hy (ι → ℝ)} (hx : Reads a x) : ‖g x‖ ≲[thin] stepR p := by
  simpa only [iteratedFDeriv_zero_apply] using (h ha hx 0).2 0 (fun j => j.elim0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
