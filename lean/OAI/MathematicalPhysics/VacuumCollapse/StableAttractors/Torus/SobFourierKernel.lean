module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobTotal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierEuclid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported -- internal
import Mathlib.LinearAlgebra.Matrix.DotProduct

-- internal

/-!
# Euclidean kernels for torus multipliers

Given an integrable Euclidean kernel with transform `m`, its convolution
at scale `r` is a continuous-to-continuous torus operator with multiplier
`m(r k)`. Fubini and dominated convergence give this without periodizing
the kernel (`convolution_scaled`).

We apply this to compactly supported symbols of class `C^(d+1)`, for which
`ift m` works as kernel, obtaining a synthesis formula (`syn_multiplier`)
and sup bounds uniform in the scale (`cBdD_low`). For symbols vanishing
on a neighborhood of the origin we also gain a factor of the scale per
derivative on the input (`cBdD_annulus`): write `m` as a sum of coordinate
functions times symbols of the same kind, and let the coordinates act as
derivatives.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory

variable {d : ℕ} {f K m : X d → ℂ}

-- begin internal

private lemma fc_integral {F : X d → X d → ℂ}
    (h : Integrable (Function.uncurry F) ((μ d).prod volume))
    (k : Z d) :
    fc (fun x => ∫ y, F x y) k = ∫ y, fc (fun x => F x y) k := by
  rw [fc]
  simp_rw [← integral_const_mul]
  apply integral_integral_swap
  refine h.mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul h.1)
    (.of_forall fun p => ?_)
  simp [Function.uncurry]

-- end internal

theorem convolution_scaled (pf : Per f) {a b : ℝ} (hf : CBd 0 f a)
    (hK : Mass volume K b) (r : ℝ) :
    let g := fun x => ∫ y, K y * f (x - r • y)
    Per g ∧ CBd 0 g (b*a) ∧ fc g = (fun k => ft K (r • lat k)) * fc f := /-impl-/ by
  have hc := hf.continuous
  have hb x y : ‖K y * f (x - r • y)‖ ≤ a * ‖K y‖ := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf.le _) (norm_nonneg _)
  have hj x : AEStronglyMeasurable (fun y => K y * f (x - r • y)) volume :=
    hK.int.1.mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hi := hK.int.norm.const_mul a
  refine ⟨?_, CBd.zero_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x k
    simp_rw [add_sub_right_comm x (step k), pf _ k]
  · exact continuous_of_dominated hj (fun x => .of_forall (hb x)) hi
      (.of_forall fun y => by fun_prop)
  · rw [mul_comm b]
    exact fun x => (hK.scale hf.nonneg (hj x) (hb x)).le
  funext k
  rw [fc_integral, Pi.mul_apply, ft, ← integral_mul_const]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    simp_rw [fc_const_mul, sub_eq_add_neg, fc_translate pf]
    rw [Pi.smul_apply, transD, wave_neg, wave_smul, smul_neg]
    rw [smul_eq_mul, ← mul_assoc, mul_comm (K y)]
  · unfold Function.uncurry
    refine (hi.comp_snd _).mono' ((hK.int.comp_snd _).1.mul ?_)
      (.of_forall fun p => hb p.1 p.2)
    exact Continuous.aestronglyMeasurable (by fun_prop)

/-- Compact spectrum, so `syn` is a finite sum. -/
theorem fast_spectral (hm : HasCompactSupport m) (u : D d) :
    Fast ((m ∘ lat) * u) := /-impl-/ by
  obtain ⟨r, hr⟩ := hm.isBounded.subset_closedBall 0
  apply Fast.of_finite ((finite_lat r 0).subset ?_)
  intro k hk
  have hk' : m (lat k) ≠ 0 := left_ne_zero_of_mul hk
  exact hr (subset_tsupport _ hk')

theorem syn_multiplier (pm : HasCompactSupport m) (hm : ContDiff ℝ (d+1 : ℕ) m)
    (pf : Per f) (hf : Continuous f) (x : X d) :
    syn ((m ∘ lat) * fc f) x = ∫ y, ift m y * f (x-y) := /-impl-/ by
  obtain ⟨a, -, hb⟩ := pf.bounded hf
  obtain ⟨pg, bg, eq⟩ := convolution_scaled pf (CBd.zero_iff.mpr ⟨hf, hb⟩)
    (Mass.of_integrable (integrable_ift_compact hm pm)) 1
  rw [ft_ift_compact hm pm] at eq
  simp only [one_smul] at pg bg eq
  have hsum := (fast_spectral pm (fc f)).summable
  change _ = (m ∘ lat) * fc f at eq
  rw [← eq] at hsum ⊢
  rw [syn_fc pg bg.continuous hsum]

/-- `C⁰` estimate uniform in the frequency scale. (`R > 0` here only for
parallel with `cBdD_annulus`.) -/
theorem cBdD_low (pm : HasCompactSupport m) (hm : ContDiff ℝ (d+1 : ℕ) m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R a : ℝ} {u}, 0 < R → CBdD 0 u a →
      CBdD 0 ((fun k => m (R⁻¹ • lat k)) * u) (C*a) := /-impl-/ by
  have h := Mass.of_integrable (integrable_ift_compact hm pm)
  have hK := h.weaken (le_add_of_nonneg_right zero_le_one)
  refine ⟨(∫ x, ‖ift m x‖)+1, by positivity, ?_⟩
  intro R a u _ hu
  obtain ⟨f, pf, bf, rfl⟩ := hu
  obtain ⟨pg, bg, eq⟩ := convolution_scaled pf bf hK R⁻¹
  rw [ft_ift_compact hm pm] at eq
  exact ⟨_, pg, bg, eq⟩

-- begin internal

private lemma decomp {n : ℕ} (pm : HasCompactSupport m) (hm : ContDiff ℝ n m)
    (h0 : 0 ∉ tsupport m) :
    ∃ g : Fin d → X d → ℂ, (∀ i, HasCompactSupport (g i)) ∧
      (∀ i, ContDiff ℝ n (g i)) ∧ (∀ i, 0 ∉ tsupport (g i)) ∧
      ∀ ξ, m ξ = ∑ i, g i ξ * ξ i := by
  let g := fun i (ξ : X d) => m ξ * Complex.ofRealCLM (ξ i / dotProduct ξ ξ)
  have hs (i) : 0 ∉ tsupport (g i) := fun h => h0 (tsupport_mul_subset_left h)
  refine ⟨g, fun _ => pm.mul_right, ?_, hs, ?_⟩
  · intro i
    refine contDiff_smul_of_tsupport hm (fun ξ h => ?_)
    unfold dotProduct
    fun_prop (disch := exact mt dotProduct_self_eq_zero.mp (ne_of_mem_of_not_mem h h0))
  · intro ξ
    by_cases h : ξ = 0
    · simp [h, image_eq_zero_of_notMem_tsupport h0]
    simp only [g, Complex.ofRealCLM_apply, mul_assoc, ← Finset.mul_sum,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, div_mul_eq_mul_div, ← Finset.sum_div]
    have hx : ξ ⬝ᵥ ξ ≠ 0 := mt dotProduct_self_eq_zero.mp h
    rw [← dotProduct, div_self hx, Complex.ofReal_one, mul_one]

-- end internal

/-- Fixed symbol supported away from zero gains decay on C^n. -/
theorem cBdD_annulus (pm : HasCompactSupport m) (hm : ContDiff ℝ (d+1 : ℕ) m)
    (h0 : 0 ∉ tsupport m) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R a : ℝ} {u}, 0 < R → CBdD n u a →
      CBdD 0 ((fun k => m (R⁻¹ • lat k)) * u) (C*(R^n)⁻¹*a) := /-impl-/ by
  induction n generalizing m with
  | zero => simpa using cBdD_low pm hm
  | succ n ih =>
    obtain ⟨g, pg, hg, h0g, e⟩ := decomp pm hm h0
    choose C hC H using fun i => ih (pg i) (hg i) (h0g i)
    have : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
    refine ⟨(∑ i, C i)+1, by positivity, ?_⟩
    intro R a u hR hu
    have eq : (fun k => m (R⁻¹ • lat k)) * u =
        (-Complex.I * (R : ℂ)⁻¹) • (∑ i, (fun k => g i (R⁻¹ • lat k)) * dp i u) := by
      funext k
      simp only [Pi.mul_apply, e, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dp, Complex.ofReal_mul, Complex.ofReal_inv, lat, Complex.ofReal_intCast]
      conv_lhs => rw [← one_mul (_ * u k), ← show -Complex.I * Complex.I = 1 by simp]
      ring
    rw [eq]
    have sum := sum_induction₂ (s := Finset.univ) (CBdD 0) CBdD.add CBdD.zero
      (fun i _ => H i hR (hu.dp i))
    refine (sum.smul _).mono ?_
    have := hu.nonneg
    rw [← Finset.sum_mul, ← Finset.sum_mul, norm_mul, norm_neg, Complex.norm_I,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, add_mul, add_mul,
      pow_succ, mul_inv]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
