module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Laplace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Line integrals for the explicit formulas

Fourier inversion on Re z = 1
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

local notation "lap" => P1.laplace
open Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate

variable {ι : Type}

namespace Line

open scoped Real

def Z (y : ℝ) : ℂ := 1 + Complex.I*y

lemma re (y) : (Z y).re = 1 := by simp [Z]

lemma one_le (y) : 1 ≤ ‖Z y‖ := by simpa [re] using Complex.re_le_norm (Z y)

lemma upper (y) : ‖Z y‖ ≤ 1 + |y| := by
  refine (norm_add_le _ _).trans ?_
  simp

lemma continuous_Z : Continuous Z := by unfold Z; fun_prop

/-- We assume only a little decay. -/
structure Test (φ : ℝ → ℂ) : Prop where
  continuous : Continuous φ
  compact : HasCompactSupport φ
  decay : ∃ C : ℝ, ∀ y : ℝ, ‖lap φ (Z y)‖ ≤ C / (1+|y|)^6

variable (φ : ℝ → ℂ)

def H (y : ℝ) : ℂ := lap φ (Z y) / (2*π)

/-- Line integral against H. -/
structure Integrates (f : ℂ → ℂ) (a : ℂ) : Prop where
  integrable : Integrable (fun y => f (Z y) * H φ y)
  eq : (∫ y, f (Z y) * H φ y) = a

variable {φ}

section

variable {f g : ℂ → ℂ} {a b : ℂ}

lemma integrates_zero : Integrates φ (fun _ => 0) 0 := ⟨by simp, by simp⟩

lemma Integrates.congr (h : Integrates φ f a) (he : ∀ y, f (Z y) = g (Z y)) :
    Integrates φ g a :=
  ⟨by simpa only [he] using h.integrable, by simpa only [he] using h.eq⟩

lemma Integrates.const_mul (h : Integrates φ f a) (c : ℂ) :
    Integrates φ (fun z => c * f z) (c * a) where
  integrable := by simpa only [mul_assoc] using h.integrable.const_mul c
  eq := by simp_rw [mul_assoc,integral_const_mul,h.eq]

lemma Integrates.add (h : Integrates φ f a) (h' : Integrates φ g b) :
    Integrates φ (fun z => f z + g z) (a + b) where
  integrable := by simpa only [add_mul] using! h.integrable.add h'.integrable
  eq := by simp_rw [add_mul,integral_add h.integrable h'.integrable, h.eq, h'.eq]

end

namespace Test

variable (h : Test φ)
include h

lemma laplace (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (z*x) * φ x) :=
  (Continuous.mul (by fun_prop) h.continuous).integrable_of_hasCompactSupport
    (h.compact.mul_left)

lemma continuous_lap : Continuous (lap φ) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (P1.analyticAt_laplace (.of_forall h.laplace)).continuousAt

lemma continuous_H : Continuous (H φ) :=
  (h.continuous_lap.comp continuous_Z).div_const _

lemma lap_integrable_cube :
    Integrable (fun y => ‖Z y‖^3 * ‖lap φ (Z y)‖) := by
  obtain ⟨C,hC⟩ := h.decay
  refine ((integrable_one_add_norm (r := 3) (by simp)).const_mul C).mono'
    (((continuous_Z.norm.pow 3).mul
      (h.continuous_lap.comp continuous_Z).norm).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg (by positivity),
    Real.rpow_ofNat]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (upper y) _)
    (hC y) (by positivity) (by positivity)) ?_
  rw [Real.norm_eq_abs]
  exact le_of_eq (by field_simp)

lemma lap_integrable : Integrable (fun y => lap φ (Z y)) :=
  h.lap_integrable_cube.mono' (h.continuous_lap.comp continuous_Z).aestronglyMeasurable
    (.of_forall fun y => le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le y)))

lemma integrable : Integrable (H φ) := h.lap_integrable.div_const _

lemma cube : Integrable (fun y => ‖Z y‖^3 * ‖H φ y‖) := by
  unfold H
  simp_rw [norm_div, ← mul_div_assoc]
  exact h.lap_integrable_cube.div_const _

lemma first : Integrable (fun y => Z y * H φ y) := by
  refine h.cube.mono' (continuous_Z.mul h.continuous_H).aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_mul]
  gcongr
  exact le_self_pow₀ (one_le y) (by decide)

lemma series {f : ι → ℂ → ℂ} {c : ι → ℝ} {g : ℂ → ℂ} {a : ι → ℂ}
    (hi : ∀ i, Integrates φ (f i) (a i))
    (hc : Summable c) (hbound : ∀ i y, ‖f i (Z y)‖ ≤ c i * ‖Z y‖^3)
    (he : ∀ y, HasSum (fun i => f i (Z y)) (g (Z y))) :
    HasSum a (∫ y, g (Z y) * H φ y) := by
  let r : Function.support c → ι := Subtype.val
  have hz i (hi' : i ∉ range r) y : f i (Z y) = 0 := by
    have : c i = 0 := by_contra fun hn => hi' ⟨⟨i,hn⟩,rfl⟩
    simpa [this] using hbound i y
  have := hc.countable_support.to_subtype
  rw [← (show Function.Injective r from Subtype.val_injective).hasSum_iff
    (fun i h' => by rw [← (hi i).eq]; simp [hz i h'])]
  rw [show a ∘ r = fun i => ∫ y, f (r i) (Z y) * H φ y from
    funext fun i => (hi _).eq.symm]
  apply hasSum_integral_of_dominated_convergence (fun i y =>
    c (r i) * (‖Z y‖^3 * ‖H φ y‖))
  · exact fun i => (hi _).integrable.aestronglyMeasurable
  · intro i
    filter_upwards with y
    rw [norm_mul,← mul_assoc]
    gcongr
    exact hbound _ _
  · exact .of_forall fun y => (hc.comp_injective Subtype.val_injective).mul_right _
  · simp_rw [tsum_mul_right]
    exact h.cube.const_mul _
  · exact .of_forall fun y => ((Subtype.val_injective.hasSum_iff
      (fun i h' => hz i h' y)).mpr (he y)).mul_right _

/-! ## Inversion -/

lemma wave (x : ℝ) :
    Integrates φ (fun z => Complex.exp (-z * x)) (φ x) where
  integrable := by
    refine (h.integrable.norm.const_mul (Real.exp (-x))).mono' ?_ ?_
    · exact ((continuous_Z.neg.mul continuous_const).cexp.mul h.continuous_H).aestronglyMeasurable
    · filter_upwards with y
      simp [Complex.norm_exp, re]
  eq := by
    let g (t : ℝ) := Complex.exp (1*t) * φ t
    have hl y : lap φ (Z y) = P1.laplace g (Complex.I*y) := by
      rw [Z, add_comm]
      exact (P1.laplace_mul_exp _ _ _).symm
    have iv := P1.laplace_inversion (f := g) (h.laplace 1)
      (by simp_rw [← hl]; exact h.lap_integrable)
      (x := x) ((Continuous.mul (by fun_prop) h.continuous).continuousAt)
    simp_rw [H,hl,← mul_div_assoc,integral_div]
    rw [show φ x = Complex.exp (-x) * g x by
      dsimp [g]; rw [← mul_assoc,← Complex.exp_add,one_mul,neg_add_cancel,Complex.exp_zero,one_mul],
      ← iv, ← mul_div_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add, Z]
    ring_nf

section Positive

variable (hs : tsupport φ ⊆ Ioi 0)
include hs

omit h in
lemma vanishes : φ =ᶠ[𝓝 0] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun hh => lt_irrefl (0:ℝ) (hs hh))

lemma one : Integrates φ (fun _ => 1) 0 := by
  simpa [(vanishes hs).self_of_nhds] using h.wave 0

lemma linear : Integrates φ (fun z => z) 0 := by
  let F (x y : ℝ) := Complex.exp (-Z y*x) * H φ y
  let G (x y : ℝ) := -(Complex.exp (-Z y*x) * (Z y * H φ y))
  have hd : HasDerivAt (fun x => ∫ y, F x y) (∫ y, G 0 y) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (Ioi_mem_nhds (by norm_num : (-1:ℝ) < 0))
      (.of_forall fun x => (h.wave x).integrable.aestronglyMeasurable)
      (h.wave 0).integrable ?_ ?_ (h.first.norm.const_mul (Real.exp 1)) ?_).2
    · simpa [G] using! h.first.neg.aestronglyMeasurable
    · filter_upwards with y
      intro x (hx : -1 < x)
      simp [G, Complex.norm_exp, re]
      gcongr
      linarith
    · filter_upwards with y
      intro x _
      dsimp only [F, G]
      convert! ((Complex.ofRealCLM.hasDerivAt.const_mul (-Z y)).cexp.mul_const
        (H φ y)) using 1
      simp
      ring
  rw [show (fun x => ∫ y, F x y) = φ from funext fun x => (h.wave x).eq] at hd
  have he := hd.unique ((hasDerivAt_const _ (0:ℂ)).congr_of_eventuallyEq (vanishes hs))
  exact ⟨h.first, by simpa [G,integral_neg] using he⟩

lemma affine (a b : ℂ) : Integrates φ (fun z => a + b*z) 0 := by
  simpa using ((h.one hs).const_mul a).add ((h.linear hs).const_mul b)

end Positive

lemma pole_pos {w : ℂ} (hw : w.re < 1) :
    Integrates φ (fun z => (z-w)⁻¹)
      (∫ x in Ioi (0:ℝ), Complex.exp (w*x) * φ x) := by
  let f (y x : ℝ) := Complex.exp ((w-Z y)*x) * H φ y
  have hi : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Ioi 0))) := by
    refine (h.integrable.norm.mul_prod
      (integrableOn_exp_mul_Ioi (sub_neg.mpr hw) 0)).mono' ?_ ?_
    · dsimp [Function.uncurry,f]
      have := h.continuous_H
      have := continuous_Z
      fun_prop
    · filter_upwards with p
      simp [Function.uncurry, f, Complex.norm_exp, re, mul_comm]
  have hx y : (Z y - w)⁻¹ * H φ y = ∫ x in Ioi 0, f y x := by
    unfold f
    rw [integral_mul_const,integral_exp_mul_complex_Ioi (by simpa [re])]
    rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,← neg_sub (Z y) w,neg_div_neg_eq,one_div]
  have hy x : (∫ y, f y x) = Complex.exp (w*x) * φ x := by
    simp_rw [f, sub_eq_add_neg,add_mul,Complex.exp_add,mul_assoc,
      integral_const_mul,(h.wave x).eq]
  constructor
  · simp_rw [hx]
    exact hi.integral_prod_left
  · simp_rw [hx]
    rw [integral_integral_swap hi]
    simp_rw [hy]

section Positive

variable (hs : tsupport φ ⊆ Ioi 0)
include hs

lemma pole {w : ℂ} (hw : w.re < 1) :
    Integrates φ (fun z => (z-w)⁻¹) (lap φ w) := by
  convert h.pole_pos hw using 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx'
  exact mul_eq_zero_of_right _ (by_contra fun hn =>
    hx' (hs (subset_tsupport φ hn)))

end Positive

end Test

end Line

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
