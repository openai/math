module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Laplace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Blaschke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedOrder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Impl.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Right
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1


namespace Demo

open Real Set MeasureTheory Filter Common Interpolation
open scoped ContDiff Topology

variable {f P : ℝ → ℝ} {B : ℝ}

abbrev Decay (B : ℝ) (f : ℝ → ℝ) := HasDecay B (fun _ : Unit => f)
abbrev hat (f : ℝ → ℝ) := laplace (fun x => (f x : ℂ))

lemma decay_compact (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (B : ℝ) :
    Decay B f :=
  .of_compact (finite_range _) (fun _ => hs) (fun _ => hc)

lemma Decay.conv (hf : Decay B f) {z : ℂ} (hz : |z.re| < B) :
    LaplaceAt (fun x => (f x : ℂ)) z :=
  hf.ofReal.laplaceAt hz ()

lemma hat_zero (f : ℝ → ℝ) : hat f 0 = ↑(∫ x, f x) := by
  simp [hat, laplace, integral_complex_ofReal]

private lemma cosine (hf : Decay B f) (hB : 0 < B) (y : ℝ) :
    Integrable (fun x => cos (y*x) * f x) ∧
    (hat f (iy y)).re = ∫ x, cos (y*x) * f x := by
  have h := (hf.conv (iy_ok hB y)).integrable
  constructor
  · simpa [Complex.exp_re] using h.re
  · simpa [hat, laplace, Complex.exp_re] using (integral_re h).symm

/-- Nonzero nonnegative smooth compactly supported bump. -/
structure Bump (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  nonneg : ∀ x, 0 ≤ f x
  nz : ∃ x, 0 < f x

lemma Bump.decay (hf : Bump f) (B : ℝ) : Decay B f :=
  decay_compact hf.smooth hf.compact B

lemma Bump.integral_pos (hf : Bump f) : 0 < ∫ x, f x := by
  obtain ⟨x,hx⟩ := hf.nz
  exact integral_pos_of_integrable_nonneg_nonzero hf.smooth.continuous
    (hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact)
    hf.nonneg hx.ne'

lemma exists_bump (y : ℝ) :
    ∃ f, Bump f ∧ ∀ x ∈ tsupport f, 0 < cos (y*x) := by
  have h : {x | 0 < cos (y*x)} ∈ 𝓝 0 :=
    (isOpen_lt continuous_const (show Continuous (fun x => cos (y*x)) by fun_prop)).mem_nhds
      (by simp)
  obtain ⟨f,hf,hc,hs,hn,hz⟩ := exists_contDiff_tsupport_subset (n := ⊤) h
  exact ⟨f, ⟨hs,hc,fun x => (hn ⟨x,rfl⟩).1, 0, by simp [hz]⟩, fun _ hx => hf hx⟩


private lemma cosine_lower (hp : Decay B P) (hn : ∀ x, 0 ≤ P x) (hB : 0 < B)
    {δ : ℝ} (hδ : 0 < δ) :
    -(hat P (iy δ)).re ≤
      (2/B * decayNorm B 0 (fun _ : Unit => P)) / rexp (B * π / (2*δ)) := by
  let N := decayNorm B 0 (fun _ : Unit => P)
  let r := π / 2 / δ
  have hr : 0 < r := by unfold r; positivity
  have he : δ * r = π / 2 := mul_div_cancel₀ _ hδ.ne'
  let F := (Iic (-r)).indicator (fun x => rexp (B*x))
  let G := (Ioi r).indicator (fun x => rexp (-B*x))
  have hF : Integrable F :=
    (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_mul_Iic hB _)
  have hG : Integrable G :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi (by simpa) _)
  obtain ⟨hi,h⟩ := cosine hp hB δ
  rw [h, ← integral_neg]
  refine (integral_mono hi.neg ((hF.add hG).const_mul N) ?_).trans ?_
  · intro x
    change -(cos (δ*x) * P x) ≤ N * (F x + G x)
    have hall : -(cos (δ*x) * P x) ≤ N * rexp (-B * |x|) := by
      refine le_trans ?_ (hp.apply_le () x)
      rw [← neg_mul, Real.norm_of_nonneg (hn x)]
      exact mul_le_of_le_one_left (hn x) (neg_le.mp (neg_one_le_cos _))
    rcases le_or_gt x (-r) with hl|hl
    · have := show ¬r < x by linarith
      simpa [F,G,indicator, hl,this, abs_of_neg (show x < 0 by linarith)] using hall
    rcases le_or_gt x r with hh|hh
    · have hc : 0 ≤ cos (δ*x) := by
        apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> rw [← he]
        · rw [← mul_neg]
          gcongr
        · gcongr
      simpa [F,G,indicator, hl.not_ge, hh.not_gt] using mul_nonneg hc (hn x)
    · simpa [F,G,indicator, hl.not_ge, hh, abs_of_pos (hr.trans hh)] using hall
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hF hG]
    unfold F G
    rw [integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
      integral_exp_mul_Iic hB, integral_exp_mul_Ioi (by simpa),
      show B * π / (2*δ) = B * r by unfold r; ring,
      mul_neg, neg_mul, exp_neg]
    exact le_of_eq (by unfold N; ring)

lemma exists_input : ∃ f : ℝ → ℝ,
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ∫ x, f x = -2 := by
  obtain ⟨g,hg,-⟩ := exists_bump 0
  refine ⟨fun x => (-2 / ∫ t, g t) * g x,
    contDiff_const.mul hg.smooth, hg.compact.mul_left, ?_⟩
  rw [integral_const_mul, div_mul_cancel₀ _ hg.integral_pos.ne']

theorem exponential_cost (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hi : ∫ x, f x = -2) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ B : ℝ, 0 < B →
    ∀ P : ℝ → ℝ, (∀ x, 0 ≤ P x) → Decay B P → hat P (iy δ) = hat f (iy δ) →
      rexp (B * π / (2*δ)) ≤ 2/B * decayNorm B 0 (fun _ : Unit => P) := by
  have ha : AnalyticAt ℂ (hat f) (iy 0) :=
    ((decay_compact hs hc 1).conv (iy_ok zero_lt_one _)).analyticAt
  have h : ContinuousAt (fun y => (hat f (iy y)).re) 0 :=
    Complex.continuous_re.continuousAt.comp (ha.continuousAt.comp
      (show Continuous iy by unfold iy; fun_prop).continuousAt)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ), (hat f (iy δ)).re ≤ -1 :=
    (h.tendsto.eventually (ge_mem_nhds (by norm_num [hat_zero, hi]))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ h' B hB P hn hp he
  rw [← one_le_div₀ (exp_pos _)]
  exact le_trans (by rw [he]; linarith) (cosine_lower hp hn hB hδ)


/-- Multiplicity at 1/2+iy; cf. `riemann_order`. -/
abbrev zetaMult (y : ℝ) : ℕ := mult (1 : Irr Gal(ℚ/ℚ)) y

def WTerm (f : ℝ → ℝ) (y : ℝ) : ℝ := zetaMult y * ‖hat f (iy y)‖ ^ 2 / 2

lemma Decay.summable (hf : Decay B f) (hB : 0 < B) : Summable (WTerm f) := by
  let C := 2 / (B - 0) * 3 ^ 1 * decayNorm B 1 (fun _ : Unit => fun x => (f x : ℂ))
  apply Summable.div_const
  refine ((mult_summable (1 : Irr Gal(ℚ/ℚ))).mul_right (C^2)).of_nonneg_of_le
    (fun y => by positivity) (fun y => ?_)
  rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  gcongr
  rw [le_div_iff₀' (by positivity)]
  refine le_trans ?_ (hf.ofReal.laplace_rapid hB (z:=iy y) (by simp) 1 ())
  exact mul_le_mul_of_nonneg_right (by norm_num [iy]) (norm_nonneg _)

lemma wTerm_nonneg (f : ℝ → ℝ) (y : ℝ) : 0 ≤ WTerm f y := by
  unfold WTerm; positivity

lemma wTerm_pos (f : ℝ → ℝ) (y : ℝ) :
    0 < WTerm f y ↔ 0 < zetaMult y ∧ hat f (iy y) ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (wTerm_nonneg ..), ne_comm]
  simp [WTerm, Nat.pos_iff_ne_zero]

lemma Decay.zero_of_w_zero (hf : Decay B f) (hB : 0 < B)
    (h : ∑' y, WTerm f y = 0) (y : ℝ) (hy : 0 < zetaMult y) :
    hat f (iy y) = 0 :=
  not_not.mp fun hn => ((hf.summable hB).tsum_pos (wTerm_nonneg f) y
    ((wTerm_pos f y).mpr ⟨hy,hn⟩)).ne' h

theorem Bump.positive (hf : Bump f) (y : ℝ) (hy : 0 < zetaMult y)
    (hc : ∀ x ∈ tsupport f, 0 < cos (y*x)) :
    0 < (hat f (iy y)).re ∧ 0 < ∑' t, WTerm f t := by
  have h : 0 < (hat f (iy y)).re := by
    obtain ⟨x,hx⟩ := hf.nz
    obtain ⟨hi,e⟩ := cosine (hf.decay 1) zero_lt_one y
    rw [e]
    refine integral_pos_of_integrable_nonneg_nonzero
      (Continuous.mul (by fun_prop) hf.smooth.continuous) hi (fun t => ?_)
      (mul_pos (hc x (subset_tsupport _ hx.ne')) hx).ne'
    by_cases ht : f t = 0
    · simp [ht]
    · exact mul_nonneg (hc t (subset_tsupport _ ht)).le (hf.nonneg t)
  refine ⟨h, ((hf.decay 1).summable zero_lt_one).tsum_pos (wTerm_nonneg f) y
    ((wTerm_pos ..).mpr ⟨hy,?_⟩)⟩
  intro e
  simp [e] at h

/-- Full cancellation (intended for inputs with exponential decay,
so absolute convergence and holomorphy are separate). -/
def Cancels (f : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, (zetaMult y : ℕ∞) ≤ analyticOrderAt (hat f) (iy y)

lemma Cancels.wTerm (hf : Cancels f) (y : ℝ) : WTerm f y = 0 := by
  by_contra hn
  obtain ⟨hy,h⟩ := (wTerm_pos ..).mp ((wTerm_nonneg ..).lt_of_ne (Ne.symm hn))
  exact h (analyticOrderAt_ne_zero.mp
    ((Nat.cast_pos (α := ℕ∞)).mpr hy |>.trans_le (hf y)).ne').2

theorem cancellation_tail (hB : 0 < B) (hf : Decay B f) (T : ℝ) :
    ∃ P : ℝ → ℝ, (∀ x, 0 ≤ P x) ∧ tsupport P ⊆ Ici T ∧
      Decay B P ∧ Decay B (f + P) ∧ Cancels (f + P) := by
  let g : Gal(ℚ/ℚ) → ℝ → ℝ := fun _ => f
  have hg : HasDecay B g := hf.reindex (fun _ => ())
  obtain ⟨_,_,_,h⟩ := padding_artin ℚ (half_pos hB) (half_le_self hB.le) zero_lt_one
  obtain ⟨p,hp,-⟩ := h (.Ici T) (hg.neg.mono (half_le_self hB.le))
  have hj : JetMatch (maxMult ℚ) (g + p) 0 := by
    simpa using JetMatch.refl.add hp.jets hB hg hg hp.decay hg.neg
  have hd : Decay B (p 1) := hp.decay.reindex (fun _ => 1)
  have hs : Decay B (f + p 1) := hf.add hd
  refine ⟨p 1, hp.nonneg 1,
    closure_minimal (fun x hx => not_not.mp (fun hn => hx (hp.zero 1 x hn))) isClosed_Ici,
    hd, hs, ?_⟩
  intro y
  have ha : AnalyticAt ℂ (hat (f + p 1)) (iy y) :=
    (hs.conv (iy_ok hB y)).analyticAt
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
  intro k hk
  have hy : y ≠ 0 := by
    rintro rfl
    rw [zetaMult, mult_one_zero] at hk
    omega
  exact ((hj y k (hk.trans_le (mult_le_max ..))).eq hy 1).trans (jet_zero ..)

end Demo


namespace Demo

open Interpolation Common Set Filter
open scoped ContDiff

section Poisson
open ArtinRep

private def L (a : ℝ) : ℝ :=
  (logDeriv (xi (triv ℚ)) (center 0 + a)).re

open Complex in
private lemma log_estimate :
    ∃ C : ℝ, ∀ {a : ℝ}, 2 ≤ a → |2 * L a - Real.log a| ≤ C := by
  obtain ⟨C,-,h⟩ := xi_ld_sharp
  refine ⟨2 * C, fun {a} ha => ?_⟩
  let s := center 0 + a
  have hn : ‖s‖ = 1/2+a := by
    rw [show s = ↑(1/2 + a : ℝ) by simp [s,center]]
    exact norm_real _ |>.trans (Real.norm_of_nonneg (by linarith))
  have hc := (abs_re_le_norm _).trans
    (h (triv ℚ) s (by simp [s]; linarith) a (by linarith) (by linarith))
  rw [sub_re, ofReal_re] at hc
  change |L a - _| ≤ _ at hc
  simp at hc
  exact abs_le.mpr ⟨by linarith [abs_le.mp hc], by linarith [abs_le.mp hc]⟩

private def p (a y : ℝ) : ℝ := a / (a^2 + y^2)

private lemma poisson {a : ℝ} (ha : 2 ≤ a) :
    HasSum (fun y : ℝ => zetaMult y * p a y) (L a) := by
  rw [L, ← xi_eq (A := (1 : Irr Gal(ℚ/ℚ)).artin) (A' := triv ℚ) (by intro; simp)]
  simpa only [p, sub_zero] using Impl.poisson (1 : Irr Gal(ℚ/ℚ))
    (show 3/2 ≤ a by linarith) 0

private def weight (a y : ℝ) : ℝ := a * (p a y - 3/4 * p (2*a) y)

private lemma weight_bound {a : ℝ} (ha : 0 < a) (y : ℝ) :
    weight a y ≤ if |y| ≤ 3*a then 1 else 0 := by
  unfold weight p
  split
  · rw [mul_sub, mul_div_assoc']
    exact (sub_le_self _ (by positivity)).trans
      ((div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg y]))
  · rename_i hy
    have h : (3*a)^2 ≤ y^2 := by rw [← sq_abs y]; gcongr; exact le_of_not_ge hy
    apply mul_nonpos_of_nonneg_of_nonpos ha.le
    rw [sub_nonpos, show 3/4 * ((2*a) / ((2*a)^2 + y^2)) =
      a * (3/2 / ((2*a)^2 + y^2)) by ring, ← mul_one_div a]
    apply mul_le_mul_of_nonneg_left _ ha.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

open Real in
private lemma difference_large : ∀ᶠ a in atTop, log a / 16 < L a - 3/4 * L (2*a) := by
  obtain ⟨C,h⟩ := log_estimate
  filter_upwards [eventually_ge_atTop 2,
    tendsto_log_atTop.eventually (eventually_gt_atTop (14*C+6*log 2))]
    with a ha hl
  have h' := h (show 2 ≤ 2*a by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h'
  linarith [abs_le.mp (h ha), abs_le.mp h']

/-- ≫ r log r zeros with multiplicity in |ordinate| ≤ r. Indeed
we localize the Poisson identity by taking a linear combination
which still sees the main term but with the combined weight
nonpositive outside this range. -/
theorem lower_count :
    ∀ᶠ a : ℝ in atTop, ∃ s : Finset ℝ, (∀ y ∈ s, |y| ≤ 3*a) ∧
      a * (Real.log a / 16) < ∑ y ∈ s, (zetaMult y : ℝ) := by
  filter_upwards [eventually_ge_atTop 2, difference_large] with a ha h
  have ha0 : 0 < a := by linarith
  have hp : HasSum (fun y => (zetaMult y : ℝ) * weight a y)
      (a * (L a - 3/4 * L (2*a))) := by
    convert! ((poisson ha).sub
      ((poisson (by linarith : 2 ≤ 2*a)).mul_left (3/4))).mul_left a using 2 with y
    unfold weight
    ring
  obtain ⟨s,hs⟩ := (hp.eventually
    (lt_mem_nhds (mul_lt_mul_of_pos_left h ha0))).exists
  refine ⟨s.filter (fun y => |y| ≤ 3*a), fun y hy => (Finset.mem_filter.mp hy).2, ?_⟩
  rw [Finset.sum_filter]
  refine hs.trans_le (Finset.sum_le_sum (fun y _ => ?_))
  exact (mul_le_mul_of_nonneg_left (weight_bound ha0 y) (Nat.cast_nonneg (zetaMult y))).trans
    (by split <;> simp)

lemma exists_zero : ∃ y : ℝ, 0 < zetaMult y := by
  obtain ⟨a,ha,s,-,h⟩ := ((eventually_gt_atTop 1).and lower_count).exists
  by_contra! hn
  simp [Nat.eq_zero_of_le_zero (hn _)] at h
  exact h.not_ge (mul_nonneg (by linarith) (div_nonneg (Real.log_pos ha).le (by norm_num)))

end Poisson

open Metric Real MeasureTheory MeromorphicOn

private lemma jensen {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F univ) (h0 : F 0 ≠ 0)
    (hm : ∀ y, (zetaMult y : ℕ∞) ≤ analyticOrderAt F (iy y))
    {r M : ℝ} (hr : 0 < r) (hM : 1 ≤ M) (hb : ∀ z ∈ sphere 0 (2*r), ‖F z‖ ≤ M)
    (s : Finset ℝ) (hs : ∀ y ∈ s, |y| ≤ r) :
    ∑ y ∈ s, (zetaMult y : ℝ) ≤ log (M / ‖F 0‖) / log 2 := by
  let D := divisor F (closedBall 0 r)
  have hJ := AnalyticOnNhd.sum_divisor_le (show 0 < |r| by positivity)
    (R := 2*r) (by simp [abs_of_pos hr]; linarith) hM (hF.mono (subset_univ _))
    h0 (by simpa [abs_of_pos hr] using hb)
  rw [mul_div_cancel_right₀ _ hr.ne', abs_of_pos hr] at hJ
  refine le_trans ?_ hJ
  have hD : AnalyticOnNhd ℂ F (closedBall 0 r) := hF.mono (subset_univ _)
  have hpoint (y : ℝ) (hy : y ∈ s) : (zetaMult y : ℤ) ≤ D (iy y) := by
    have hn : analyticOrderAt F (iy y) ≠ ⊤ :=
      fun e => h0 (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ _) (analyticOrderAt_eq_top.mp e) (mem_univ _))
    have hz : iy y ∈ closedBall 0 r := by simpa [iy] using hs y hy
    let n := (analyticOrderAt F (iy y)).toNat
    have e : (n : ℕ∞) = _ := _root_.ENat.natCast_toNat hn
    unfold D
    rw [AnalyticOnNhd.divisor_apply hD hz, ← e]
    exact Int.ofNat_le.mpr (_root_.ENat.natCast_le_natCast.mp ((hm y).trans e.ge))
  suffices h : ∑ y ∈ s, (zetaMult y : ℤ) ≤ ∑ᶠ z, D z by exact_mod_cast h
  refine le_trans (Finset.sum_le_sum hpoint) ?_
  have inj : Function.Injective iy := fun x y h => by simpa using congrArg Complex.im h
  rw [← Finset.sum_image (f := fun z => D z) inj.injOn]
  have fin := D.finiteSupport (isCompact_closedBall ..)
  rw [finsum_eq_sum_of_support_subset _ (s := s.image iy ∪ fin.toFinset)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => AnalyticOnNhd.divisor_nonneg hD _)
  · simp

variable {f P : ℝ → ℝ}

/-- A bump cannot cancel by itself. -/
theorem Bump.not_cancels (hf : Bump f) : ¬ Cancels f := by
  intro hm
  have hf0 : ‖hat f 0‖ = ∫ x, f x := by
    rw [hat_zero, Complex.norm_real, Real.norm_of_nonneg hf.integral_pos.le]
  have h0 : 0 < ‖hat f 0‖ := hf0.symm ▸ hf.integral_pos
  have han : AnalyticOnNhd ℂ (hat f) univ := fun z _ =>
    ((hf.decay (|z.re| + 1)).conv (lt_add_one _)).analyticAt
  obtain ⟨H,hH,hsupp⟩ := hf.compact.isBounded.subset_closedBall_lt 0 0
  have hgrowth (z : ℂ) : ‖hat f z‖ ≤ rexp (‖z‖ * H) * ‖hat f 0‖ := by
    rw [hf0, ← integral_const_mul]
    apply norm_integral_le_of_norm_le
      ((hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact).const_mul _)
    filter_upwards with x
    rw [laplace_kernel_norm, Complex.norm_real, Real.norm_of_nonneg (hf.nonneg x)]
    by_cases hx : f x = 0
    · simp [hx]
    have hb : |x| ≤ H := by simpa using hsupp (subset_tsupport _ hx)
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((le_abs_self _).trans ?_)) (hf.nonneg x)
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_re_le_norm _) hb (abs_nonneg _) (norm_nonneg _)

  -- At r = 3a we have lower ≫ a log a; Jensen gives upper ≤ a(6H/log 2).
  have he : Tendsto (fun a => rexp (2 * (3*a) * H) * ‖hat f 0‖) atTop atTop :=
    ((tendsto_exp_atTop.comp
      (((tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3)).const_mul_atTop
        (by norm_num : (0:ℝ) < 2)).atTop_mul_const hH)).atTop_mul_const h0)
  obtain ⟨a,ha,hl,he',s,hs,hlo⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_log_atTop.eventually (eventually_ge_atTop (16 * (6*H/log 2)))).and
      ((he.eventually (eventually_ge_atTop 1)).and lower_count))).exists
  have hj := jensen han (norm_pos_iff.mp h0) hm
    (show 0 < 3*a by positivity) he'
    (fun z hz => by simpa [show ‖z‖ = _ by simpa using hz] using hgrowth z)
    s hs
  rw [mul_div_cancel_right₀ _ h0.ne', log_exp,
    show 2 * (3*a) * H / log 2 = a * (6*H/log 2) by ring] at hj
  exact (hlo.trans_le hj).not_ge
    (mul_le_mul_of_nonneg_left (by linarith) ha.le)

theorem Bump.unbounded (hf : Bump f)
    (hs : ContDiff ℝ ∞ P) (hn : ∀ x, 0 ≤ P x)
    (hm : Cancels (f + P)) : ¬ HasCompactSupport P := by
  intro hP
  obtain ⟨x,hx⟩ := hf.nz
  have hg : Bump (f + P) :=
    ⟨hf.smooth.add hs, hf.compact.add hP,
      fun y => add_nonneg (hf.nonneg y) (hn y),
      x, add_pos_of_pos_of_nonneg hx (hn x)⟩
  exact hg.not_cancels hm

end Demo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
