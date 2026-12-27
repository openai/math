module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Rolle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Realizes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.ChartDomain


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open InnerProductSpace Chart P5 P5.Unique P3.Potential
open Metric Real MeasureTheory
open scoped Topology ComplexConjugate

structure RegularTail (h : ℂ → ℝ) (s : ℝ) : Prop where
  harmonic : HarmonicOnNhd h (region s)
  even : ∀ z ∈ region s, h (conj z) = h z
  growth : UnitGrowth h (region s)
  decay : Tendsto (fun x : ℝ => h x) atTop (𝓝 0)

def Tail (f : ℂ → ℝ) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ h : ℂ → ℝ, AEOn f h (region s) ∧ RegularTail h s

variable {f g : ℂ → ℝ} {s : ℝ}

lemma RegularTail.add (hf : RegularTail f s) (hg : RegularTail g s) :
    RegularTail (f + g) s where
  harmonic := fun z hz => (hf.harmonic z hz).add (hg.harmonic z hz)
  even z hz := by simp [hf.even z hz, hg.even z hz]
  decay := by simpa using hf.decay.add hg.decay
  growth := by
    obtain ⟨C,hC,m,h₁⟩ := hf.growth
    obtain ⟨D,hD,n,h₂⟩ := hg.growth
    refine ⟨C+D, by positivity, max m n, fun z hz => ?_⟩
    have hi := (hf.harmonic.continuousOn.mono hz).integrableOn_compact (μ := volume)
      (isCompact_closedBall ..)
    have hj := (hg.harmonic.continuousOn.mono hz).integrableOn_compact (μ := volume)
      (isCompact_closedBall ..)
    have h := integral_mono ((hi.add hj).abs) (hi.abs.add hj.abs) (fun z => abs_add_le ..)
    refine h.trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hi.abs hj.abs, add_mul]
    refine (add_le_add (h₁ _ hz) (h₂ _ hz)).trans ?_
    gcongr <;> simp

lemma RegularTail.smul (hf : RegularTail f s) (r : ℝ) :
    RegularTail (r • f) s where
  harmonic z hz := (hf.harmonic z hz).const_smul ..
  even z hz := by simp [hf.even z hz]
  decay := by simpa using hf.decay.const_mul r
  growth := by
    obtain ⟨C,hC,m,h₁⟩ := hf.growth
    refine ⟨(|r|+1)*C, by positivity, m, fun z hz => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul (by linarith) (h₁ _ hz) (by positivity) (by positivity)

lemma Tail.add (hf : Tail f) (hg : Tail g) : Tail (f+g) := by
  filter_upwards [hf,hg] with s ⟨_,e,h⟩ ⟨_,e',h'⟩ using ⟨_, e.add e', h.add h'⟩

lemma Tail.smul (hf : Tail f) (r : ℝ) : Tail (r • f) := by
  filter_upwards [hf] with s ⟨_,e,h⟩ using ⟨_, e.const_smul r, h.smul r⟩

lemma Tail.sub (hf : Tail f) (hg : Tail g) : Tail (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

lemma Tail.congr (hf : Tail f) (he : ∀ᶠ s in atTop, AEOn f g (region s)) :
    Tail g := by
  filter_upwards [hf,he] with s ⟨_,e,h⟩ hs using ⟨_, hs.symm.trans e,h⟩

lemma Tail.good (hf : Tail f) :
    ∀ᶠ s in atTop, HasHarmonicRep f (region s) := by
  filter_upwards [hf] with s ⟨_,e,h⟩ using ⟨_,h.harmonic,e⟩

private lemma agrees (hf : RegularTail f s) (hs : 0 ≤ s) (he : AEOn g f (region s)) :
    ∀ᶠ x : ℝ in atTop, regular g x = f x := by
  filter_upwards [eventually_ray hs] with x hx
  exact (AtomicAt.of_harmonic_eq (hf.harmonic _ hx) (he.germ (isOpen_region hs) hx)).2.2

lemma Tail.decay (hf : Tail f) :
    Tendsto (fun x : ℝ => regular f x) atTop (𝓝 0) := by
  obtain ⟨s,hs,_,e,h⟩ := ((eventually_ge_atTop 0).and hf).exists
  exact h.decay.congr' (EventuallyEq.symm (agrees h hs e))

lemma Tail.unique (hf : Tail f) {U : Set ℂ}
    (ho : IsOpen U) (hc : IsPreconnected U)
    (hu : ∀ᶠ s in atTop, region s ⊆ U)
    (hat : AtomicOn f U) {a b : ℝ} (hb : 0 < b)
    (he : ∀ᶠ n : ℕ in atTop, regular f ((a+b*n:ℝ) : ℂ) = 0) :
    AEOn f 0 U := by
  obtain ⟨s,hs,hu,g,e,h⟩ := ((eventually_ge_atTop 0).and (hu.and hf)).exists
  refine hat.identity .zero ho hc (isOpen_region hs)
    (by rw [inter_eq_self_of_subset_right hu]; exact region_nonempty _)
    (e.trans (.of_eqOn (isOpen_region hs) ?_))
  apply uniqueness (a := a) hs h.harmonic h.even h.growth hb
  filter_upwards [he, (progression_tendsto hb a).eventually (agrees h hs e)]
    with n hn he using he.symm.trans hn


private lemma normalized_decay {g : ℂ → ℝ} (hs : 0 ≤ s)
    (hf : Normalized f)
    (he : AEOn f g (region s)) (hg : HarmonicOnNhd g (region s)) :
    Tendsto (fun x : ℝ => g x) atTop (𝓝 0) := by
  obtain ⟨θ,hθ,h⟩ := hf.decay
  let d := min θ (1/2)
  have hd : 0 < d := by unfold d; positivity
  have ht := h.tendsto_div_nhds_zero.div_const (π*d^2)
  rw [zero_div] at ht

  refine squeeze_zero_norm' ?_ ht
  have hd' : d < 1 := (min_le_right ..).trans_lt (by norm_num)
  filter_upwards [eventually_gt_atTop 0, eventually_closedBall_subset hs hd'] with x hx hsub
  rw [norm_eq_abs, div_div]
  apply (abs_harmonic_le (by positivity) (hg.mono hsub)).trans
  rw [show π * (d*x)^2 = x^2 * (π*d^2) by ring,
    ← integral_congr_ae (show (fun z => |f z|) =ᵐ[_] (fun z => |g z|) from (he.mono hsub).fun_comp abs)]
  gcongr 1
  exact abs_mono (hf.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall ..))
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (min_le_left ..) hx.le))

lemma Tail.normalized (hf : Normalized f)
    (hr : (fun z => f (conj z)) =ᵐ[volume] f)
    (hs : ∀ᶠ s in atTop, HasHarmonicRep f (region s)) :
    Tail f := by
  filter_upwards [hs, eventually_ge_atTop 0] with s ⟨g,hg,he⟩ hs
  refine ⟨g,he,hg,?_,?_,normalized_decay hs hf he hg⟩
  · have hm := mapsTo_conj_region hs
    refine fun z hz => AEOn.eqOn (f := fun z => g (conj z)) ?_ (isOpen_region hs)
      (hg.continuousOn.comp Complex.continuous_conj.continuousOn hm) hg.continuousOn hz
    apply AEOn.trans _ he
    apply AEOn.trans _ (ae_restrict_of_ae hr)

    exact he.symm.comp_tendsto
      ((Complex.conjLIE.measurePreserving.quasiMeasurePreserving.restrict hm).tendsto_ae)
  · obtain ⟨C,hC,n,h⟩ := unit_growth hf
    refine ⟨C,hC,n,fun z hz => ?_⟩
    rw [← integral_congr_ae (show (fun z => |f z|) =ᵐ[_] (fun z => |g z|) from (he.mono hz).fun_comp abs)]
    exact h z

lemma Tail.zero : Tail 0 :=
  Tail.normalized .zero (EventuallyEq.refl ..) (Eventually.of_forall fun _ => .zero)

lemma Tail.sum {I : Type*} {k : Finset I} {f : I → ℂ → ℝ}
    (h : ∀ i ∈ k, Tail (f i)) :
    Tail (∑ i ∈ k, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Tail.add) Tail.zero h

lemma eventually_right {P : ℂ → Prop} (h : ∀ᶠ z in comap Complex.re atTop, P z) :
    ∀ᶠ s in atTop, ∀ z ∈ region s, P z := by
  obtain ⟨U,hu,h⟩ := h
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_mem_set.mpr hu)
  filter_upwards [eventually_ge_atTop (R+3)] with s hs z hz
  exact h (hR z.re (by linarith only [re_region hz, hs]))

open Common
variable {E : Euler Nat.Primes} {σ : ℝ}

lemma eventually_half (σ : ℝ) :
    ∀ᶠ s in atTop, region s ⊆ {z | σ < z.re} :=
  eventually_right (tendsto_comap.eventually (eventually_gt_atTop σ))

lemma Tail.euler (h : E.Good σ) (hr : E.IsReal) :
    Tail (fun z => log ‖E.L z‖) := by
  have ht : Tendsto (fun z => log ‖E.L z‖) (comap Complex.re atTop) (𝓝 0) := by
    simpa using h.tendsto_L.norm.log (by simp)
  filter_upwards [eventually_right (ht.abs.eventually (ge_mem_nhds (show |(0:ℝ)| < 1 by simp))),
    eventually_half (σ+1)] with s hb hs
  have hh : HarmonicOnNhd (fun z => log ‖E.L z‖) (region s) :=
    fun _ hz => (h.analyticAt_L (hs hz)).harmonicAt_log_norm (h.L_ne_zero (hs hz))
  refine ⟨_, EventuallyEq.refl .., hh, fun z hz => ?_, ?_,
    ht.comp (tendsto_comap_iff.mpr tendsto_id)⟩
  · rw [h.log_norm_L (show σ+1 < (conj z).re by rw [Complex.conj_re]; exact hs hz),
      h.log_norm_L (hs hz), ← hr.conj_logL, Complex.conj_re]

  · refine ⟨volume.real (closedBall (0:ℂ) 1) + 1, by positivity, 0, fun z hz => ?_⟩
    refine le_trans (setIntegral_mono_on
      ((hh.continuousOn.abs.mono hz).integrableOn_compact (isCompact_closedBall ..))
      (continuousOn_const.integrableOn_compact (isCompact_closedBall ..))
      measurableSet_closedBall (fun _ hw => hb _ (hz hw))) ?_
    rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_closedBall_center]
    simp

lemma Tail.restore (hf : Tail f) (h : E.Good σ) (hr : E.IsReal) (S : Finset Nat.Primes) :
    Tail (restore E f S) := by
  apply (((hf.smul (2:ℝ)⁻¹).sub ((Tail.euler (h.without S) (hr.without S)).sub
    (Tail.euler h hr)))).congr
  filter_upwards [eventually_half (σ+1),eventually_ge_atTop 0] with s hsub hs
  refine AEOn.of_eqOn (isOpen_region hs) (fun z hz => ?_)
  have hzr : σ+1 < z.re := hsub hz
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, P5.restore,
    h.L_without hzr, norm_mul,
    log_mul (norm_ne_zero_iff.mpr (h.DS_ne_zero (by linarith only [hzr]) S))
      (norm_ne_zero_iff.mpr (h.L_ne_zero hzr))]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
