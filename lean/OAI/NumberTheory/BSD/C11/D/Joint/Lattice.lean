module

public import OAI.NumberTheory.BSD.C04.Herm.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C11
open Filter
open scoped Topology

variable {ι κ : Type*}

/-- An integer probe as a real probe. -/
def rvec (x : ι → ℤ) : ι → ℝ := fun i => x i

lemma rvec_apply (x : ι → ℤ) (i : ι) : rvec x i = (x i : ℝ) := rfl

@[simp] lemma rvec_zero : rvec (0 : ι → ℤ) = 0 := by ext; simp [rvec_apply]
@[simp] lemma rvec_neg (x : ι → ℤ) : rvec (-x) = -rvec x := by ext; simp [rvec_apply]
@[simp] lemma rvec_add (x y : ι → ℤ) : rvec (x + y) = rvec x + rvec y := by ext; simp [rvec_apply]
@[simp] lemma rvec_sub (x y : ι → ℤ) : rvec (x - y) = rvec x - rvec y := by ext; simp [rvec_apply]

lemma rvec_zsmul (n : ℤ) (x : ι → ℤ) :
    rvec (n • x) = (n : ℝ) • rvec x := by ext; simp [rvec_apply]

lemma rvec_nsmul (n : ℕ) (x : ι → ℤ) :
    rvec (n • x) = (n : ℝ) • rvec x := by ext; simp [rvec_apply]

lemma rvec_single [DecidableEq ι] (i : ι) (a : ℤ) :
    rvec (Pi.single i a) = Pi.single i (a : ℝ) := by
  ext j
  by_cases h : j = i <;> simp [rvec_apply, h]

/-- Rounding at scale n. -/
def raster (n : ℕ) (x : ι → ℝ) : ι → ℤ := fun i => ⌊n * x i⌋

lemma tendsto_rvec_raster (x : ι → ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • rvec (raster n x)) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have low : Tendsto (fun n : ℕ => x i - 1 / n) atTop (𝓝 (x i)) := by
    simpa using tendsto_const_nhds (x := x i) |>.sub tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    change x i - 1 / n ≤ (n : ℝ)⁻¹ * ↑⌊(n : ℝ) * x i⌋
    rw [le_inv_mul_iff₀ (Nat.cast_pos.mpr hn), mul_sub, one_div, mul_inv_cancel₀ (by positivity)]
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (Int.floor_le _)

/-- Rational-scale verification of a closed predicate on probes. -/
theorem rvecScaleInduction {p : (ι → ℝ) → Prop} (x : ι → ℝ)
    (closed : IsClosed {x | p x})
    (int : ∀ y : ι → ℤ, ∀ n : ℕ, 0 < n → p ((n : ℝ)⁻¹ • rvec y)) :
    p x := by
  apply closed.mem_of_tendsto (tendsto_rvec_raster _)
  filter_upwards [eventually_gt_atTop 0] with n hn using int _ _ hn

theorem rvecScaleInduction₂ {p : (ι → ℝ) → (κ → ℝ) → Prop} (x : ι → ℝ) (y : κ → ℝ)
    (closed : IsClosed {z : (ι → ℝ) × (κ → ℝ) | p z.1 z.2})
    (int : ∀ x : ι → ℤ, ∀ y : κ → ℤ, ∀ n : ℕ, 0 < n →
      p ((n : ℝ)⁻¹ • rvec x) ((n : ℝ)⁻¹ • rvec y)) :
    p x y := by
  apply closed.mem_of_tendsto ((tendsto_rvec_raster x).prodMk_nhds (tendsto_rvec_raster y))
  filter_upwards [eventually_gt_atTop 0] with n hn using int _ _ _ hn

theorem rvecInduction {p : (ι → ℝ) → Prop} (x : ι → ℝ)
    (closed : IsClosed {x | p x})
    (int : ∀ y : ι → ℤ, p (rvec y))
    (smul : ∀ c : ℝ, 0 < c → ∀ x, p x → p (c • x)) :
    p x := rvecScaleInduction _ closed fun _ _ _ => smul _ (by positivity) _ (int _)

/-! ## Quadratic interpolation -/

/-- Half cross difference. -/
def halfPolar {G : Type*} [AddCommGroup G] (f : G → ℝ) (x y : G) : ℝ :=
  (f (x+y) - f x - f y) / 2

lemma halfPolar_symm {G : Type*} [AddCommGroup G] (f : G → ℝ) (x y : G) :
    halfPolar f x y = halfPolar f y x := by
  unfold halfPolar
  rw [add_comm x]
  ring

/-- Symmetric matrix via basis evaluation, defined off the parallelogram locus too. -/
def latticeGram [DecidableEq ι] (f : (ι → ℤ) → ℝ) : Herm ι ℝ where
  mat := Matrix.of fun i j => halfPolar f (Pi.single i 1) (Pi.single j 1)
  herm := Matrix.ext fun i j => halfPolar_symm f (Pi.single j 1) (Pi.single i 1)

lemma latticeGram_apply [DecidableEq ι] (f : (ι → ℤ) → ℝ) (i j : ι) :
    latticeGram f i j = halfPolar f (Pi.single i 1) (Pi.single j 1) := rfl

/-- The parallelogram law. -/
def ParLaw {G : Type*} [AddCommGroup G] (f : G → ℝ) : Prop :=
  ∀ x y, f (x+y) + f (x-y) = 2 * f x + 2 * f y

namespace ParLaw
variable {G : Type*} [AddCommGroup G] {f : G → ℝ}

lemma of_le (h : ∀ x y, f (x+y) + f (x-y) ≤ 2 * f x + 2 * f y)
    (double : ∀ x, f (x+x) = 4 * f x) : ParLaw f := by
  intro x y
  apply le_antisymm (h x y)
  have h' := h (x+y) (x-y)
  rw [show x+y+(x-y) = x+x by abel, show x+y-(x-y) = y+y by abel, double, double] at h'
  linear_combination h'/2

lemma zero (h : ParLaw f) : f 0 = 0 := by
  have H := h 0 0
  rw [add_zero, sub_zero] at H
  linear_combination -H/2

lemma diag (h : ParLaw f) (x : G) : halfPolar f x x = f x := by
  unfold halfPolar
  have H := h x x
  rw [sub_self, h.zero] at H
  linear_combination H/2

lemma left (h : ParLaw f) (x y z : G) :
    halfPolar f (x+y) z = halfPolar f x z + halfPolar f y z := by
  have H (x y : G) :
      halfPolar f (x+y) z + halfPolar f (x-y) z = 2 * halfPolar f x z := by
    unfold halfPolar
    rw [show x+y+z = x+z+y by abel, show x-y+z = x+z-y by abel]
    linear_combination (h (x+z) y - h x y) / 2
  have hb := H 0 (x-y)
  rw [zero_add, zero_sub, neg_sub,
    show halfPolar f 0 z = 0 by simp [halfPolar, h.zero]] at hb
  have hy := H y x
  rw [add_comm y] at hy
  linear_combination (H x y + hy - hb) / 2

variable [Fintype ι] [DecidableEq ι]

private lemma expand {f : (ι → ℤ) → ℝ} (h : ParLaw f) (x y : ι → ℤ) :
    halfPolar f x y =
      ∑ i, (x i : ℝ) * halfPolar f (Pi.single i (1 : ℤ)) y := by
  let g : (ι → ℤ) →+ ℝ :=
    { toFun := fun z => halfPolar f z y
      map_zero' := by simp [halfPolar, h.zero]
      map_add' := fun _ _ => h.left _ _ y }
  change g x = ∑ i, (x i : ℝ) * g (Pi.single i 1)
  have hx : x = ∑ i, (x i) • (Pi.single i 1 : ι → ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [hx]
  simp_rw [map_sum, map_zsmul, zsmul_eq_mul]

/-- Integer interpolation. -/
theorem quad_latticeGram {f : (ι → ℤ) → ℝ} (h : ParLaw f) (x : ι → ℤ) :
    (latticeGram f).quad (rvec x) = f x := by
  rw [← h.diag x, h.expand x x, Herm.quad_eq, star_trivial]
  unfold dotProduct Matrix.mulVec
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  rw [halfPolar_symm, h.expand]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [halfPolar_symm, mul_comm]
  rfl

end ParLaw
end OAI.NumberTheory.BSD.C11
