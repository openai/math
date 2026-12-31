module

public import OAI.NumberTheory.Langlands.ArchBounds

/-!
# Integrability and basic algebra for the archimedean distribution
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands


variable {μ ν : ℂ} {h g : ℝ → ℂ} {x : ℝ}

/-- Absolute integrability of the defining integrand. -/
def ArchIntegrable (μ : ℂ) (h : ℝ → ℂ) : Prop :=
  IntegrableOn (archIntegrand μ h) (Ioi 0)

lemma archIntegrand_exp_mul (μ z : ℂ) (h : ℝ → ℂ) :
    archIntegrand μ (fun x ↦ exp (z*x) * h x) =
      archIntegrand (μ-z) h := by
  ext x : 1
  simp only [archIntegrand, ← mul_assoc, ← exp_add, ofReal_zero, mul_zero, add_zero]
  ring_nf

lemma archDist_exp_mul (μ z : ℂ) (h : ℝ → ℂ) :
    archDist μ (fun x ↦ exp (z*x) * h x) =
      archDist (μ-z) h := by
  simp [archDist, archIntegrand_exp_mul]

lemma archIntegrand_add (μ : ℂ) (h g : ℝ → ℂ) :
    archIntegrand μ (fun x ↦ h x + g x) =
      fun x ↦ archIntegrand μ h x + archIntegrand μ g x := by
  ext x : 1
  unfold archIntegrand
  ring

lemma ArchIntegrable.add (hh : ArchIntegrable μ h) (hg : ArchIntegrable μ g) :
    ArchIntegrable μ (fun x ↦ h x + g x) := by
  rw [ArchIntegrable, archIntegrand_add]
  exact Integrable.add hh hg

lemma archDist_add (hh : ArchIntegrable μ h) (hg : ArchIntegrable μ g) :
    archDist μ (fun x ↦ h x + g x) = archDist μ h + archDist μ g := by
  unfold archDist
  rw [archIntegrand_add, integral_add hh hg]
  ring

lemma archIntegrand_const_mul (μ c : ℂ) (h : ℝ → ℂ) :
    archIntegrand μ (fun x ↦ c * h x) =
      fun x ↦ c * archIntegrand μ h x := by
  ext x : 1
  unfold archIntegrand
  ring

lemma ArchIntegrable.const_mul (hh : ArchIntegrable μ h) (c : ℂ) :
    ArchIntegrable μ (fun x ↦ c * h x) := by
  rw [ArchIntegrable, archIntegrand_const_mul]
  exact Integrable.const_mul hh c

lemma archDist_const_mul (μ c : ℂ) (h : ℝ → ℂ) :
    archDist μ (fun x ↦ c * h x) = c * archDist μ h := by
  unfold archDist
  rw [archIntegrand_const_mul, integral_const_mul]
  ring

lemma archDist_sub (hh : ArchIntegrable μ h) (hg : ArchIntegrable μ g) :
    archDist μ (fun x ↦ h x - g x) = archDist μ h - archDist μ g := by
  have e := archDist_add hh (hg.const_mul (-1))
  rw [archDist_const_mul] at e
  simpa only [neg_one_mul, ← sub_eq_add_neg] using e

@[simp] lemma archDist_zero (μ : ℂ) : archDist μ (fun _ ↦ 0) = 0 := by
  simp [archDist, archIntegrand]

lemma archDist_congr (μ : ℂ) (e : ∀ x, 0 ≤ x → h x = g x) :
    archDist μ h = archDist μ g := by
  unfold archDist
  rw [e 0 le_rfl]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x (hx : 0 < x)
  rw [archIntegrand, archIntegrand, e x hx.le, e 0 le_rfl]

@[fun_prop] lemma measurable_archIntegrand (μ : ℂ) (hh : Measurable h) :
    Measurable (archIntegrand μ h) := by
  unfold archIntegrand
  fun_prop

variable {R C : ℝ}

lemma archIntegrand_one (μ : ℂ) (h : ℝ → ℂ) (x : ℝ) :
    archIntegrand μ h x =
    archKernel 1 x * (exp ((1/2-μ)*x) * h x - h 0) := by
  rw [archIntegrand_eq, mul_sub, ← mul_assoc,
    show 1/2 - μ = -(μ-1/2) by ring, archKernel_mul_exp]
  ring_nf

/-- Uniform integrable majorant for compactly supported Lipschitz-at-zero tests. -/
lemma archIntegrand_bound (μ : ℂ) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ {C : ℝ} {h : ℝ → ℂ}, ‖h 0‖ ≤ C →
      (∀ x, R < x → h x = 0) →
      ∀ {x : ℝ}, 0 < x → ‖h x - h 0‖ ≤ C * x →
        ‖archIntegrand μ h x‖ ≤ archDensity 1 x * x * (B * C) := by
  let z := 1/2-μ
  let D := Real.exp (‖z‖*R)
  have hD : 1 ≤ D := Real.one_le_exp (by positivity)
  let B := D * (1 + ‖z‖)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hD (by linarith [norm_nonneg z])
  refine ⟨B, by linarith, fun {C h} h0 hs x hx hl ↦ ?_⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans h0
  rw [archIntegrand_one, norm_mul, norm_archKernel _ hx, one_re,
    show archDensity 1 x * x * (B*C) = archDensity 1 x * (B * (C*x)) by ring]
  apply mul_le_mul_of_nonneg_left _ (archDensity_pos _ hx).le
  rcases lt_or_ge R x with hr|hr
  · rw [hs x hr, mul_zero, ← hs x hr]
    exact hl.trans (le_mul_of_one_le_left (by positivity) hB)
  have hz : (z*x).re ≤ ‖z‖*R := by
    apply (re_le_norm _).trans
    rw [norm_mul, norm_real, Real.norm_of_nonneg hx.le]
    gcongr
  have he : ‖exp (z*x)‖ ≤ D := by rw [norm_exp]; exact Real.exp_le_exp.mpr hz
  have he' : ‖exp (z*x)-1‖ ≤ D * (‖z‖ * x) := by
    simpa [abs_of_pos hx] using norm_exp_sub_exp_le (w := 0) hz
      (by rw [zero_re]; positivity)
  change ‖exp (z*x) * h x - h 0‖ ≤ _
  rw [show exp (z*x)*h x - h 0 = exp (z*x) * (h x - h 0) + (exp (z*x)-1)*h 0 by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul]
  calc
    _ ≤ D * (C*x) + D * (‖z‖ * x) * C := by
      have : 0 ≤ D := by linarith
      gcongr
    _ = _ := by unfold B; ring

lemma archIntegrable_of_compact (μ : ℂ)
    (hm : Measurable h) (hs : HasCompactSupport h)
    (hl : ∀ x, ‖h x - h 0‖ ≤ C * |x|) :
    ArchIntegrable μ h := by
  obtain ⟨r, hr⟩ := hs.bddAbove
  have hz (x : ℝ) (hx : max 0 r < x) : h x = 0 := by
    by_contra hn
    exact hx.not_ge ((hr (subset_tsupport _ hn)).trans (le_max_right ..))
  obtain ⟨B, _, hb⟩ := archIntegrand_bound μ (le_max_left 0 r)
  refine ((integrable_archDensity_mul zero_lt_one).integrable.mul_const
    (B * max ‖h 0‖ C)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  apply hb (le_max_left ..) hz hx
  refine (hl x).trans ?_
  rw [abs_of_pos hx]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (le_of_lt hx)

end OAI.NumberTheory.Langlands
