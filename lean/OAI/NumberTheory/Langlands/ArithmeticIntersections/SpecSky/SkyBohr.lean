module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bohr
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkySamples
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernel
public import OAI.MeasureTheory.Langlands.MeasureCentralization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernelMode
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernelCorr
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.MixedCentral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CharMoment

/-!
# Recurrent shifts of the prime pairing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

namespace SpecSky

open Analysis.Langlands MeasureTheory.Langlands

open Multiplicative
open scoped Frobenius Matrix Real Topology ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable {s : SpecSky E S h}
variable [T2Space G] [SecondCountableTopology G]

/-- The centrally averaged laws used in the energy argument. -/
def averaged (_s : SpecSky E S h) (p : Nat.Primes) := centralize (h p)

omit [T2Space G] in
instance averaged_prob (s : SpecSky E S h) (p) : IsProbabilityMeasure (s.averaged p) := by
  have := s.input.prob
  unfold averaged
  infer_instance

omit [T2Space G] in
lemma mixed (s : SpecSky E S h) : HasMixed (kappa G) E (rawCross S s.averaged) := by
  have := s.input.prob
  exact s.input.mixed.centralize s.input.mul_right

variable {u : ℝ → ℂ}

omit [SecondCountableTopology G] in
lemma rawKernel_poly [∀ p, IsFiniteMeasure (h p)]
    (central : ∀ p, p ∉ S → IsCentralMeasure (h p))
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (X : UDual G) (A) :
    rawKernel S h (sep u (X.poly A)) =
      X.poly A 1 * timeKernel S (poleCoeff X) (traceCoeff h X) u := by
  rw [rawKernel_eq_of_mode S h central (Fine.poly hu hc X A).signal X, ← timeKernel_const_mul]
  · congr 1
    exact funext fun _ ↦ mul_comm _ _
  · intro x
    refine ⟨u x.toAdd • A, fun g ↦ ?_⟩
    rw [UDual.poly_smul]
    rfl

variable (s)

variable {d : ℝ}

omit [SecondCountableTopology G] [T2Space G] in
lemma spacing_timeKernel (hd : d ≠ 0) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (X : UDual G) :
    Tendsto (fun r ↦ timeKernel S (poleCoeff X) (traceCoeff h X) (fun x ↦ u (x-d*r)))
      bohrSpacing (𝓝 ((∫ t, angFT u t ∂s.M X) / (2 * (π:ℂ)))) := by
  have ht := (spacing_purePoint hd (integrable_angFT_of_hasCompactSupport
    (μ := s.light X) hu hc)).sub (spacing_diffuse hd (integrable_angFT_of_hasCompactSupport
      (μ := s.dark X) hu hc))
  rw [sub_zero] at ht
  refine (ht.div_const _).congr fun r ↦ ?_
  have he := (s.signed X).represents (fun x ↦ u (x-d*r))
    (hu.comp (contDiff_id.sub contDiff_const))
    (hc.comp_homeomorph (Homeomorph.subRight _))
  rw [div_eq_iff (by exact_mod_cast (show (2 * π) ≠ 0 by positivity)), mul_comm _ (2*_)]
  simp only [angFT_comp_sub_right] at he
  exact he

lemma avg_poly (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (X : UDual G) (A) :
    rawKernel S s.averaged (sep u (X.poly A)) =
      X.poly A 1 * timeKernel S (poleCoeff X) (traceCoeff h X) u := by
  have := s.input.prob
  rw [rawKernel_poly (h := s.averaged) (fun _ _ ↦ isCentralMeasure_centralize _) hu hc]
  unfold averaged
  rw [traceCoeff_centralize]

lemma spacing_kernel (hd : d ≠ 0) {F : TimeGroup G → ℂ} (k : Fine F) :
    Tendsto (fun r ↦ rawKernel S s.averaged (slide (d*r) F)) bohrSpacing
      (𝓝 (2 * s.L (hat F))) := by
  induction k with
  | zero =>
    change Tendsto (fun _ ↦ rawKernel S s.averaged 0) _ _
    simp
  | add h k i j =>
    rw [hat_add h.signal k.signal, L_add (h.fast s) (k.fast s), mul_add]
    exact (i.add j).congr fun _ ↦
      (rawKernel_add _ _ (h.slid _).signal (k.slid _).signal).symm
  | @poly u hu hc X A =>
    rw [s.L_hat_poly hu hc]
    have he (a b : ℂ) : 2 * (a / (4 * (π:ℂ)) * b) = a * (b / (2 * (π:ℂ))) := by ring
    rw [he]
    refine ((s.spacing_timeKernel hd hu hc X).const_mul _).congr fun r ↦ ?_
    rw [← s.avg_poly (u := fun x ↦ u (x-d*r)) (hu.comp (contDiff_id.sub contDiff_const))
      (hc.comp_homeomorph (Homeomorph.subRight _))]
    congr 1
    funext z
    simp [slide, sep, neg_add_eq_sub]

lemma L_hat_star {F : TimeGroup G → ℂ} (k : Fine F) :
    s.L (hat (star F)) = conj (s.L (hat F)) := by
  have h := (Complex.continuous_conj.tendsto _).comp (s.spacing_kernel one_ne_zero k)
  rw [map_mul, map_ofNat] at h
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  refine tendsto_nhds_unique (s.spacing_kernel one_ne_zero k.starred) (h.congr fun _ ↦ ?_)
  exact (rawKernel_conj _ _ _).symm

def corr (f g : Profile G) : TimeGroup G → ℂ :=
  mulCorr (kappa G) (color f) (color g)

omit [T2Space G] in
lemma rawKernel_corr [∀ p, IsFiniteMeasure (h p)] (f g : Profile G) :
    rawKernel S h (corr f g) = rawCross S h f g := by
  rw [← rawKernel_mulCorr S h f.isSignal g.isSignal]
  congr 1
  funext z
  rw [mulCorr_real, ← integral_complex_ofReal]
  simp [corr, mulCorr, color_apply]

omit [T2Space G] in
lemma L_hat_corr (f g : Profile G) :
    (2 * s.L (hat (corr f g))).re = s.cross (spec f) (spec g) := by
  rw [corr, hat_corr (color_signal _) (color_signal _)]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  rfl

omit [T2Space G] [SecondCountableTopology G] in
lemma corr_rolled (f g : Profile G) (d e : ℝ) :
    corr (roll d f) (roll e g) = slide (e-d) (corr f g) := by
  funext z
  simp only [slide, corr, color_roll, mulCorr]
  refine Eq.trans ?_ (integral_mul_left_eq_self _ ((ofAdd (-d),1) : TimeGroup G))
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [show (ofAdd (-e),1) * (y*z) =
      (ofAdd (-d),1) * y * ((ofAdd (-(e-d)),1) * z) by
    apply Prod.ext
    · apply Multiplicative.toAdd.injective
      simp; ring
    · simp]

lemma spacing_cross (f : Profile G) {g} (hg : Bright g) {d e} (hne : d ≠ e) :
    Tendsto (fun r ↦ rawCross S s.averaged (roll (d*r) f) (roll (e*r) g))
      bohrSpacing (𝓝 (s.cross (spec f) (spec g))) := by
  rw [← s.L_hat_corr]
  have k : Fine (corr f g) := Fine.corr hg (color_signal f)
  refine ((Complex.continuous_re.tendsto _).comp
    (s.spacing_kernel (sub_ne_zero.mpr hne.symm) k)).congr fun r ↦ ?_
  rw [comp_apply, sub_mul, ← corr_rolled, rawKernel_corr, Complex.ofReal_re]

omit [SecondCountableTopology G] in
lemma spacing_melts {f} (hf : Bright f) (d : ℝ) :
    s.Melts bohrSpacing (fun r ↦ spec (roll (d*r) f)) (spec f) where
  point p _ := by
    simp_rw [spec_roll]
    simpa using (spacing_phase d p.2).smul (tendsto_const_nhds (x := spec f p))
  envelope := ⟨_, (hf.fast s).fades, by simp [spec_roll, norm_smul]⟩

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
lemma spacing_disjoint (f g : Profile G) {d e} (hne : d ≠ e) :
    ∀ᶠ r in (bohrSpacing : Filter ℝ), ∀ z, roll (d*r) f z * roll (e*r) g z = 0 := by
  let overlap (p : TimeGroup G × TimeGroup G) := (p.2.1.toAdd - p.1.1.toAdd)/(d-e)
  have hc : Continuous overlap := by unfold overlap; fun_prop
  obtain ⟨b,hb⟩ := ((f.hasCompactSupport.prod g.hasCompactSupport).image hc).bddAbove
  apply spacing_atTop
  filter_upwards [eventually_gt_atTop b] with r hr z
  rw [coe_roll, coe_roll, slide, slide]
  by_contra hx
  obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hx
  apply hr.not_ge
  apply hb
  refine ⟨(_, _), ⟨subset_tsupport _ hf, subset_tsupport _ hg⟩,
    (div_eq_iff (sub_ne_zero.mpr hne)).mpr ?_⟩
  simp
  ring

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
