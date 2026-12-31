module

public import Mathlib.MeasureTheory.Group.Integral
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.LocalChar.Exponent
public import OAI.NumberTheory.Langlands.Arch.Gauss
public import OAI.Analysis.Langlands.MellinIntegral
public import OAI.NumberTheory.Langlands.MGL.Height
import OAI.NumberTheory.Langlands.MGL.HeightDet
import OAI.NumberTheory.Langlands.HeightIntegrable

/-!
# Archimedean Godement–Jacquet zeta integral

Setup and convergence for any moderate-growth coefficient.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS.GJ

open Analysis.Langlands

open Arch MGL Filter _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise Topology
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
set_option autoImplicit false

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

/-- Weight: character twist, determinant power, and standard shift. -/
def wt (a : LocalChar K) (s : ℂ) : MGL n K →* ℂ where
  toFun g := a (det g) * nu (s + (n-1)/2) g
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, map_mul, map_mul, Units.val_mul, mul_mul_mul_comm]

lemma wt_apply (a : LocalChar K) (s : ℂ) (g : MGL n K) :
    wt a s g = a (det g) * nu (s + (n-1)/2) g := rfl

@[simp] lemma wt_ne (a : LocalChar K) (s : ℂ) (g : MGL n K) : wt a s g ≠ 0 :=
  ((Group.isUnit g).map _).ne_zero

@[fun_prop] lemma continuous_wt (a : LocalChar K) (s : ℂ) :
    Continuous (wt (n := n) a s) :=
  (Units.continuous_val.comp (a.continuous.comp
    Matrix.GeneralLinearGroup.continuous_det)).mul (continuous_nu _)

lemma wt_add (a : LocalChar K) (s t : ℂ) (g : MGL n K) :
    wt a (s+t) g = nu s g * wt a t g := by
  rw [wt_apply, add_assoc, nu_add, wt_apply, mul_left_comm]

lemma norm_wt (a : LocalChar K) (s : ℂ) (g : MGL n K) :
    ‖wt a s g‖ = detNorm g ^ (a.exponent + (s.re + (n-1)/2)) := by
  rw [wt_apply, norm_mul, a.norm_apply, norm_nu, Real.rpow_add (detNorm_pos _)]
  rw [show (s + (n-1)/2).re = s.re + (n-1)/2 by simp]
  rfl

/-- Square matrices. -/
abbrev Mat (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K

/-- Square-matrix tests. -/
abbrev Test (n : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :=
  𝓢(Mat n K, ℂ)

variable [IsArch K]

/-- Integrand. -/
def fn (P : Test n K) (a : LocalChar K) (W : MGL n K → ℂ) (s : ℂ) (g : MGL n K) : ℂ :=
  P g.val * W g * wt a s g

variable {P : Test n K} {a : LocalChar K} {W : MGL n K → ℂ} {s : ℂ}

lemma continuous_fn (hw : Continuous W) : Continuous (fn P a W s) :=
  ((P.continuous.comp Units.continuous_val).mul hw).mul (continuous_wt ..)

variable [MeasurableSpace K] [BorelSpace K]

/-- Convergence for all Schwartz tests. -/
def Converges (a : LocalChar K) (W : MGL n K → ℂ) (s : ℂ) : Prop :=
  ∀ P, Integrable (fn P a W s) (localHaar n K)

/-- Integral. -/
def Z (P : Test n K) (a : LocalChar K) (W : MGL n K → ℂ) (s : ℂ) : ℂ :=
  ∫ g, fn P a W s g ∂(localHaar n K)

/-- Integral operator. -/
def T (P : Test n K) (a : LocalChar K) (W : MGL n K → ℂ) (s : ℂ) (h : MGL n K) : ℂ :=
  Z P a (fun g => W (h*g)) s

lemma analyticAt_Z (hi : ∀ᶠ t in 𝓝 s, Converges a W t) :
    AnalyticAt ℂ (Z P a W) s := by
  refine analyticAt_mellinIntegral detNorm detNorm_pos ?_ (hi.mono fun _ h => h P)
  intro t g
  have e := wt_add a t 0 g
  rw [add_zero] at e
  rw [smul_eq_mul, ← nu_apply, fn, fn, e, mul_left_comm]

/-- Moderate growth hypothesis on a coefficient. -/
def HasGrowth (W : MGL n K → ℂ) (d : ℕ) : Prop :=
  Continuous W ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖W g‖ ≤ C * localHeight g ^ d

lemma converges_right (n : ℕ) (a : LocalChar K) (d : ℕ) :
    ∀ᶠ s in comap Complex.re atTop,
      ∀ W : MGL n K → ℂ, HasGrowth W d → Converges a W s := by
  obtain ⟨m, hm⟩ := integrable_localHeight (localHaar n K)
  have : ∀ᶠ s in comap Complex.re atTop,
      ((d+m : ℕ) : ℝ) ≤ a.exponent + (s.re + (n-1)/2) := by
    rw [eventually_comap]
    filter_upwards [eventually_ge_atTop (((d+m : ℕ) : ℝ)-a.exponent-(n-1)/2)] with _ h s rfl
    linarith
  filter_upwards [this] with s hs W hw P
  obtain ⟨k, A, ha, h⟩ := height_detNorm_bound n K _ hs
  have : ∃ B, ∀ x, (1 + ‖x‖) ^ k * ‖P x‖ ≤ B := by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl P
    simp only [norm_iteratedFDeriv_zero] at this
    exact ⟨_, this⟩
  obtain ⟨B, hB⟩ := this
  obtain ⟨hc, C, hC, hw⟩ := hw
  apply (hm.const_mul (C*A*B)).mono' (continuous_fn hc).aestronglyMeasurable
  refine Eventually.of_forall fun g ↦ ?_
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (localHeight_pos g) _)]
  rw [fn, norm_mul, norm_mul]
  have hh := localHeight_pos g
  calc
    _ ≤ ‖P g.val‖ * (C * localHeight g ^ d) * ‖wt a s g‖ * localHeight g ^ m := by
      gcongr; exact hw g
    _ = C * ‖P g.val‖ * (localHeight g ^ (d+m) * ‖wt a s g‖) := by rw [pow_add]; ring
    _ ≤ C * ‖P g.val‖ * (A * (1+‖g.val‖)^k) := by
      rw [norm_wt]; exact mul_le_mul_of_nonneg_left (h g) (by positivity)
    _ = C * A * ((1+‖g.val‖)^k * ‖P g.val‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB _) (by positivity)

section Translation
omit [MeasurableSpace K] [BorelSpace K]

/-- Left multiplication of square matrices, as real linear automorphism. -/
def leftMap (g : MGL n K) : Mat n K ≃L[ℝ] Mat n K where
  toFun x := g.val * x
  invFun x := (g⁻¹).val * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' := mul_add _
  map_smul' c x := mul_smul_comm c _ x
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- Left translation of tests. -/
def left (g : MGL n K) : Test n K →L[ℂ] Test n K :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (leftMap g⁻¹)

lemma left_apply (g : MGL n K) (P : Test n K) (x) :
    left g P x = P ((g⁻¹).val * x) := rfl

lemma fn_translate (P : Test n K) (a : LocalChar K) (W : MGL n K → ℂ) (s : ℂ) (h g : MGL n K) :
    fn P a (fun x => W (h*x)) s g = wt a s h⁻¹ * fn (left h P) a W s (h*g) := by
  rw [fn, fn, left_apply, ← Units.val_mul, inv_mul_cancel_left]
  rw [mul_left_comm, ← map_mul, inv_mul_cancel_left]

end Translation

lemma Converges.translate (hi : Converges a W s) (h : MGL n K) :
    Converges a (fun x => W (h*x)) s := by
  intro P
  rw [funext (fn_translate P a W s h)]
  exact ((hi _).comp_mul_left _).const_mul _

lemma Z_translate (P : Test n K) (a : LocalChar K) (W : MGL n K → ℂ) (s : ℂ) (h : MGL n K) :
    Z P a (fun x => W (h*x)) s = wt a s h⁻¹ * Z (left h P) a W s := by
  rw [Z, funext (fn_translate P a W s h), integral_const_mul, integral_mul_left_eq_self]
  rfl

lemma T_mul (P : Test n K) (a : LocalChar K) (W : MGL n K → ℂ) (s : ℂ) (g h : MGL n K) :
    T P a W s (g*h) = wt a s h⁻¹ * T (left h P) a W s g := by
  unfold T
  rw [← Z_translate]
  simp_rw [mul_assoc]

lemma Z_add (hi : Converges a W s) (P Q : Test n K) :
    Z (P+Q) a W s = Z P a W s + Z Q a W s := by
  rw [Z, Z, Z, ← integral_add (hi _) (hi _)]
  simp only [fn, add_apply, add_mul]

lemma Z_smul (P : Test n K) (a : LocalChar K) (W : MGL n K → ℂ) (s c : ℂ) :
    Z (c • P) a W s = c * Z P a W s := by
  rw [Z, Z, ← integral_const_mul]
  simp [fn, mul_assoc]

/-- Linear dependence on the test. -/
def TLinear (hi : Converges a W s) : Test n K →ₗ[ℂ] (MGL n K → ℂ) where
  toFun P := T P a W s
  map_add' _ _ := funext fun g => Z_add (hi.translate g) _ _
  map_smul' _ _ := funext fun _ => Z_smul ..

end OAI.NumberTheory.Langlands.ArchRS.GJ
