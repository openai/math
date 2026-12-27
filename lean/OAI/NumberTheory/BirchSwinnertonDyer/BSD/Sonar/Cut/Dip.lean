module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Drop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Ladder
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Laplace inversion on far side
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open Filter MeasureTheory Set Real
open scoped Topology

local notation "γ" => Real.eulerMascheroniConstant

structure Dip (f : ℝ → ℝ) (x v : ℝ) : Prop where
  int : IntegrableOn (fun y => f y * exp (-x*y)) (Ioi 0)
  val : drop f x = v

namespace Dip

variable {x v w : ℝ} {f g : ℝ → ℝ}

lemma congr (h : Dip f x v) (e : EqOn f g (Ioi 0)) : Dip g x v := by
  have ee : (fun y => f y * exp (-x*y)) =ᵐ[volume.restrict (Ioi 0)] (fun y => g y * exp (-x*y)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y hy => by simp only [e hy]
  refine ⟨h.int.integrable.congr ee, ?_⟩
  rw [← h.val, drop, drop, integral_congr_ae ee]

lemma add (h : Dip f x v) (k : Dip g x w) :
    Dip (fun y => f y + g y) x (v+w) := by
  constructor
  · simp_rw [add_mul]
    exact h.int.integrable.add k.int.integrable
  rw [← h.val, ← k.val]
  simp only [drop, add_mul, integral_add h.int k.int, mul_add]

lemma mul (h : Dip f x v) (a : ℝ) :
    Dip (fun y => a * f y) x (a*v) := by
  constructor
  · simp_rw [mul_assoc]; exact h.int.integrable.const_mul _
  rw [← h.val]; unfold drop
  simp_rw [mul_assoc, integral_const_mul]
  ring

lemma const (hx : 0 < x) (c : ℝ) : Dip (fun _ => c) x c := by
  refine ⟨(integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0).integrable.const_mul _, ?_⟩
  rw [drop, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hx), mul_zero, Real.exp_zero]
  field_simp

private lemma gamma : (∫ y in Ioi 0, log y * exp (-y)) = - γ := by
  have h : Complex.Gamma =ᶠ[𝓝 1] Complex.GammaIntegral :=
    (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))).mono
      fun _ => Complex.Gamma_eq_integral
  have e := ((Complex.hasDerivAt_GammaIntegral (by simp)).congr_of_eventuallyEq h).unique
    Complex.hasDerivAt_Gamma_one
  simp only [sub_self, Complex.cpow_zero, one_mul, ← Complex.ofReal_mul,
    integral_complex_ofReal, ← Complex.ofReal_neg, Complex.ofReal_inj] at e
  exact e

lemma sub (h : Dip f x v) (k : Dip g x w) :
    Dip (fun y => f y - g y) x (v-w) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

lemma logarithm (hx : 0 < x) : Dip log x (- γ + -log x) := by
  have h : Dip (fun y => log (x*y)) x (- γ) := by
    have e : drop (fun y => log (x*y)) x = - γ := by
      simp_rw [drop, neg_mul]
      rw [integral_comp_mul_left_Ioi (fun y => log y * exp (-y)) 0 hx, mul_zero, gamma, smul_eq_mul]
      field_simp
    refine ⟨?_,e⟩
    by_contra i
    rw [drop, integral_undef i, mul_zero] at e
    linarith [one_half_lt_eulerMascheroniConstant]
  refine (h.add (const hx _)).congr ?_
  intro y hy
  dsimp only
  rw [Real.log_mul hx.ne' (ne_of_gt hy)]
  ring

end Dip

variable {x : ℝ}

private lemma atom (hx : 0 < x) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫ y in Ioi 0, (Ici a).indicator (fun y => c * exp (-x*y)) y) = c * exp (-x*a) / x := by
  rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr ha),
    integral_const_mul, integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_neg_of_pos hx)]
  ring

private lemma atom_complex {z : ℂ} (hz : 0 < z.re) {a : ℝ} (ha : 0 < a) (c : ℂ) :
    (∫ y : ℝ in Ioi 0, (Ici a).indicator (fun y : ℝ => c * Complex.exp (-z*y)) y) =
      c * Complex.exp (-z*a) / z := by
  rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr ha),
    integral_const_mul, integral_Ici_eq_integral_Ioi, integral_exp_mul_complex_Ioi (by simpa)]
  ring

variable {ι : Type} {u c : ι → ℝ}

lemma Ladder.dive_front (g : Ladder u)
    {z : ℂ} (hz : 0 < z.re) (hs : Summable (fun i => c i * Complex.exp (-z*u i))) :
    IntegrableOn (fun y => front u c y * Complex.exp (-z*y)) (Ioi (0:ℝ)) ∧
    HasSum (fun i => c i * Complex.exp (-z*u i)) (dive (front u c) z) := by
  have := g.countable
  let G i := (Ici (u i)).indicator (fun y : ℝ => c i * Complex.exp (-z*y))
  have p i : Integrable (G i) (volume.restrict (Ioi 0)) :=
    ((integrableOn_exp_mul_complex_Ioi (by simpa : (-z).re < 0) 0).integrable.const_mul _).indicator measurableSet_Ici
  have q : Summable (fun i => ∫ y in Ioi 0, ‖G i y‖) := by
    refine (hs.norm.div_const z.re).congr (fun i => ?_)
    simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
    rw [← atom hz (g.pos i)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases h : u i ≤ y <;> simp [G,h,Complex.norm_exp]
  have s y : front u c y * Complex.exp (-z*y) = ∑' i, G i y := by
    refine (HasSum.tsum_eq (((Complex.hasSum_ofReal.mpr (g.front_sum c y)).mul_right _).congr_fun ?_)).symm
    intro i
    by_cases h : u i ≤ y <;> simp [G,h]
  constructor
  · simp_rw [s]
    refine ⟨.tsum (fun i => (p i).1), ?_⟩
    refine lt_of_le_of_lt (lintegral_mono (fun y => enorm_tsum_le_tsum_enorm)) ?_
    rw [lintegral_tsum (fun i => (p i).1.enorm)]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (p _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) q]
    exact ENNReal.ofReal_lt_top
  simp_rw [dive, castDrop, s]
  refine ((hasSum_integral_of_summable_integral_norm p q).mul_left z).congr_fun (fun i => ?_)
  have : z ≠ 0 := by rintro rfl; simp at hz
  rw [atom_complex hz (g.pos i)]
  field_simp

lemma Ladder.dip_front (g : Ladder u)
    (hx : 0 < x) {d : ℝ} (hs : HasSum (fun i => c i * exp (-x*u i)) d) :
    Dip (front u c) x d := by
  have h := Complex.hasSum_ofReal.mpr hs
  push_cast at h
  obtain ⟨i,s⟩ := g.dive_front hx h.summable
  refine ⟨?_, Complex.ofReal_injective ((dive_real _ _).symm.trans (s.unique h))⟩
  have : IntegrableOn (fun y => ((front u c y * exp (-x*y) : ℝ) : ℂ)) (Ioi (0:ℝ)) := by
    push_cast
    exact i
  exact this.integrable.re

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
