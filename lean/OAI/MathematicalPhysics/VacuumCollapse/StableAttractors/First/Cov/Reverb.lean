module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.InBank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.SpectrumWork
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.FirstReductionVelocityStrip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave

/-!
# Decorrelation at frozen spectrum

For [V] D8. We use quarter-power
decay of the spectral covariance (`Spectre.decay`; enough also to give
an averaging gain along lines). Proof via radial integration by parts
and a velocity-type strip bound, rather than angular stationary phase.
The actual comparison with the random-wave covariance is in `Antenna`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov

set_option autoImplicit false

open scoped Dominance
open Torus Gauge Filter
open scoped ComplexConjugate Topology Accelerate
attribute [local instance] Run.curr

open MeasureTheory

/-! ## Integrating on a fixed set with a bad zone -/

/-- The integrand is bounded and gains a factor `a` away from a bad set `t`;
`t` also gains `a` in measure. Use the L¹ probe criterion: take
account of the bad zone by its own probe bound (`rare`). -/
lemma split_dom {α E : Type} [MeasureSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Run] {f : ℋ (α → E)} {a : ℋ ℝ} {s : Set α} (hs : MeasurableSet s) (hv : volume s < ⊤)
    {t : ℋ (Set α)} (ht : Ev (volume t < ⊤)) (hm : N.g.Dom (volume.real t) a)
    (hf : ∀ x : ℋ α, Ev (x ∈ s) → N.g.Dom (f x) 1 ∧ (Ev (x ∉ t) → N.g.Dom (f x) a)) :
    N.g.Dom (∫ x in s, f x) a := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa⟩
  let bad : ℋ (α → ℝ) := (toMeasurable volume t).indicator fun _ => 1
  have rare : N.g.OneProbe (volume.restrict s) bad a := by
    refine OneProbe.of_nonneg (.all (Set.indicator_nonneg (fun _ _ => zero_le_one)))
      (.all ((integrable_const _).indicator (measurableSet_toMeasurable ..))) ?_
    refine (Dom.of_le ?_).trans hm
    evt [ht] with ht
    unfold bad
    rw [integral_indicator (measurableSet_toMeasurable ..),
      setIntegral_const, smul_eq_mul, mul_one, Real.norm_of_nonneg measureReal_nonneg,
      abs_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_mono ht.ne ((Measure.restrict_le_self ..).trans_eq (measure_toMeasurable ..))
  apply OneProbe.integral
  filter_upwards [LProbe.ae (.all (ae_restrict_mem hs)), LProbe.one_le _, rare] with z hz hb hr
  by_cases ht : Ev (z.x ∈ t)
  · exact (hf _ hz).1.trans (hr.congr (ht.mono fun hx =>
      Set.indicator_of_mem (subset_toMeasurable volume t hx) _))
  · exact ((hf _ hz).2 (Ev.not_iff.mpr ht)).trans (by dominance only [hb])

/-! ## One-dimensional gain -/

def cis (r : ℝ) := Complex.exp (Complex.I * r)

lemma cis_norm (r : ℝ) : ‖cis r‖ = 1 := by simp [cis, Complex.norm_exp]

@[local fun_prop]
lemma cis_continuous : Continuous cis := by unfold cis; fun_prop

def beat (R a : ℝ) (f : ℝ → ℂ) := ∫ t in (0 : ℝ)..R, f t * cis (t*a)

lemma beat_ibp (R a : ℝ) {f : ℝ → ℂ} (h : COn 1 f (Set.uIcc 0 R)) :
    beat R a f * (Complex.I * a) =
      f R * cis (R*a) - f 0 * cis (0*a) - beat R a (pd () f) := by
  rw [beat, ← intervalIntegral.integral_mul_const]
  simp only [mul_assoc]
  refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u' := pd () f) (v := fun t => cis (t*a))
    (fun x hx => (h x hx).diff1.hasDerivAt) ?_ ?_ ?_
  · intro x _
    simpa [cis] using (((hasDerivAt_id' x).mul_const a).ofReal_comp.const_mul Complex.I).cexp
  · exact (h.pd () (l := 0) (by decide)).continuousOn.intervalIntegrable
  · apply Continuous.intervalIntegrable
    fun_prop

lemma cis_cost [Run] (r : ℋ ℝ) : N.g.Dom (cis r) 1 :=
  Dom.of_le (.all (by simp [cis_norm]))

lemma beat_cost [Run] {R : ℋ ℝ} (hr : N.g.Dom R 1) (a : ℋ ℝ) {f : ℋ (ℝ → ℂ)}
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Set.uIcc 0 R) → N.g.Sym ⊤ f t 1 1) :
    N.g.Dom (beat R a f) (1 + |a|)⁻¹ := by
  have hp (t : ℋ ℝ) (ht : Ev (t ∈ Set.uIcc 0 R)) :
      N.g.Dom (f t * cis (t*a)) 1 := by
    simpa using (h t ht).val.mul (cis_cost (t*a))
  have hb : N.g.Dom (beat R a f) 1 :=
    (Dom.intervalIntegral hp).trans (by simpa using hr)
  have hb' : N.g.Dom (beat R a (pd () f)) 1 := by
    refine (Dom.intervalIntegral (r := 1) ?_).trans (by simpa using hr)
    intro t ht
    simpa using ((h t ht).pd () (l := 0) le_top).val.mul (cis_cost (t*a))
  have hc : Ev (COn 1 f (Set.uIcc 0 R)) :=
    Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => (h t ht).uc 1 le_top
  have hd : N.g.Dom (beat R a f * (Complex.I * a)) 1 :=
    (((hp R (.all Set.right_mem_uIcc)).sub (hp 0 (.all Set.left_mem_uIcc))).sub hb').congr
      (hc.mono fun hc => (beat_ibp _ _ hc).symm)
  dominance only [hb, hd]

/-! ## Quarter-power gain -/

/-- Our decorrelation factor. -/
@[expose] public def pause (b : X 4) := (1 + ‖b‖) ^ (-0.25 : ℝ)

lemma pause_pos (b : X 4) : 0 < pause b := by unfold pause; positivity

def listen (f : X 3 → ℂ) (ω : X 3) := ∫ r, f (r • ω) ∂radVol 3

def disc : Set (X 3) := {x | 0 < len x ∧ len x < 1}

/-- Polar integration, radial integral first. The area integral is sampled
using points in the disc to allow a volume bound for exceptional directions. -/
lemma hear {f : X 3 → ℂ} (hi : Integrable f) :
    ∫ ξ, f ξ = 3 * ∫ ξ in disc, listen f (ang ξ) := by
  have hip := (integrable_unpolar (by decide) _).mpr hi
  rw [← integral_unpolar (by decide), integral_prod_symm _ hip]
  change ∫ ω, listen f ω ∂area 3 = _
  have hc : AEStronglyMeasurable (listen f) (area 3) :=
    hip.integral_prod_right.aestronglyMeasurable
  rw [area, ← Measure.map_smul _ measurable_ang.aemeasurable] at hc ⊢
  rw [integral_map measurable_ang.aemeasurable hc, integral_smul_measure]
  norm_num [disc]

def rim (g : Mat 4) (b : X 4) (δ : ℝ) : Set (X 3) :=
  {ξ | ‖ξ‖ ≤ 1 ∧ |Ray.cov g 0 ξ ⬝ᵥ b| ≤ δ}

lemma rim_finite (g : Mat 4) (b : X 4) (δ : ℝ) : volume (rim g b δ) < ⊤ :=
  (measure_mono (fun ξ h => by simpa using h.1)).trans_lt
    (isCompact_closedBall (0 : X 3) 1).measure_lt_top

lemma rim_cost [Run] {g : ℋ (Mat 4)} (hg : InBank g)
    {b : ℋ (X 4)} (hb : Ev (‖b‖ = 1)) {a : ℋ ℝ} (ha : Ev (0 < a)) :
    N.g.Dom (volume.real (rim g b (a^2))) a := by
  obtain ⟨F, hF⟩ := hg.bound
  choose C _ hc using fun t => Ray.cov_strip (F t) 1
  have hm : Ev (‖volume.real (rim g b (a^2))‖ ≤ C bank * a) := by
    evt [hg.temporal, hF, hb, ha] with ht hf hb ha
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine (hc _ _ ht hf _ hb (a^2) (by positivity)).trans ?_
    rw [Real.sqrt_sq ha.le]
  dominance only [hm, N_bank_fun C]

/-- Modulate by the wave phase at offset `b`. -/
def gliss (g : Mat 4) (f : X 3 → ℂ) (b : X 4) (ξ : X 3) :=
  cis (Ray.cov g 0 ξ ⬝ᵥ b) * f ξ

section
variable [Run]

/-- Smooth amplitude of modest support and cost (subpower). -/
structure Flutter (f : ℋ (X 3 → ℂ)) (R : ℋ ℝ) : Prop where
  one : Ev (1 ≤ R)
  size : N.g.Dom R 1
  limit : Ev (∀ ξ, f ξ ≠ 0 → ‖ξ‖ ≤ R)
  sym (ξ : ℋ (X 3)) : N.g.Sym ⊤ f ξ 1 1

namespace Flutter
variable {f : ℋ (X 3 → ℂ)} {R : ℋ ℝ} (h : Flutter f R)
include h

lemma continuous : Ev (Continuous f) := by
  simp only [continuous_iff_continuousAt]
  exact Ev.forall_iff.mpr fun ξ => ((h.sym ξ).uc 0 le_top).mono fun hc => hc.continuousAt

variable (g : ℋ (Mat 4)) (b : ℋ (X 4))

lemma gliss_integral : Ev (Integrable (gliss g f b)) := by
  evt [h.continuous, h.limit] with hc hl
  apply Continuous.integrable_of_hasCompactSupport
  · have := Ray.continuous_cov_momentum (n := 3) g 0
    unfold gliss dotProduct
    fun_prop
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (fun ξ hξ => by simpa using hl _ (right_ne_zero_of_mul hξ))

/-- On a radial ray the beat frequency is the covector pairing. -/
lemma listening {ω : ℋ (X 3)} (hω : Ev (len ω = 1)) :
    N.g.Dom (listen (gliss g f b) ω) (1 + |Ray.cov g 0 ω ⬝ᵥ b|)⁻¹ := by
  have hr : N.g.Dom (2 * R) 1 := by dominance only [h.size]
  refine (beat_cost hr _ (f := fun t => t^2 • f (t • ω)) ?_).congr ?_
  · intro t ht
    have hw : N.g.Dom ω 1 := by dominance only [hω, Ev.all (norm_le_len ω)]
    have hi : N.g.Sym ⊤ (fun r => r) t 1 1 := Drift.id.sym ((Dom.of_le
      (ht.mono fun ht => by simpa using Set.abs_sub_left_of_mem_uIcc ht)).trans hr)
    have hw : N.g.Sym ⊤ (fun r => r • ω) t 1 1 := by simpa using hi.smul (Sym.const hw)
    simpa using (hi.pow 2).smul (thenSym hw.drift.fits_one (h.sym _))
  · evt [h.limit, hω, h.one] with hl hω hr
    symm
    rw [listen, integral_radVol, beat, intervalIntegral.integral_of_le (by positivity)]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self]
    · refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      rw [gliss, Ray.cov_dil_null _ hr.1.le, smul_dotProduct, mul_comm (cis _), smul_mul_assoc]
      rfl
    · rintro r ⟨(hr : 0 < r), hn⟩
      by_contra h
      have hu := hl _ (right_ne_zero_of_mul (right_ne_zero_of_smul h))
      have hz := len_le_double (r • ω)
      rw [len_smul, abs_of_pos hr, hω, mul_one] at hz
      exact hn ⟨hr, by linarith only [hu, hz]⟩

/-- Quarter-power gain for integration with wave phase. -/
lemma sound (hg : InBank g) :
    N.g.Dom (∫ ξ, gliss g f b ξ) (pause b) := by
  suffices N.g.Dom (∫ ξ in disc, listen (gliss g f b) (ang ξ)) (pause b) by
    exact (((Dom.const (3 : ℂ)).mul this).trans (by dominance only)).congr
      ((h.gliss_integral g b).mono fun hi => (hear hi).symm)
  -- Use rim of width `pause²`, measuring resonance against this direction.
  have hd : Ev (∃ d : X 4, ‖d‖ = 1 ∧ ‖b‖ • d = b) := by
    evt []
    by_cases hb : b = 0
    · exact ⟨1, by simp [hb]⟩
    · exact ⟨‖b‖⁻¹ • b, by simp [norm_smul, hb]⟩
  obtain ⟨d, hd⟩ := Ev.exists_iff.mp hd
  refine split_dom ?_ ?_ (.all (rim_finite ..)) (rim_cost hg (hd.mono And.left) (.all (pause_pos _))) ?_
  · unfold disc
    measurability
  · exact (measure_mono (fun _ h => h.2.le)).trans_lt (isCompact_len_le _ 1).measure_lt_top
  intro ξ hξ
  have hc := h.listening g b (hξ.mono fun h => len_ang (len_pos.mp h.1))
  refine ⟨hc.trans (by dominance only), fun hn => hc.trans ?_⟩
  have hoff : Ev (‖b‖ * (pause b)^2 ≤ |len ξ * (Ray.cov g 0 (ang ξ) ⬝ᵥ b)|) := by
    evt [hξ, hd, hn] with hξ hd hn
    have hx := (norm_le_len ξ).trans hξ.2.le
    conv_rhs =>
      rw [← smul_eq_mul, ← smul_dotProduct, ← Ray.cov_dil_null _ hξ.1.le, len_smul_ang,
        ← hd.2, dotProduct_smul, smul_eq_mul, abs_mul, abs_norm]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge fun h => hn ⟨hx, h⟩) (norm_nonneg _)
  unfold pause at *
  dominance only [hoff, hξ.mono And.left, hξ.mono And.right]

end Flutter
end

/-! ## Decorrelation -/

/-- Pairing of spectral modes at the two offsets `b`, `c`. -/
@[expose] public def rang (s : Spectrum) (x : X 4) (p : JetProbe) (b : X 4)
    (q : JetProbe) (c : X 4) (a : Polar) (ξ : X 3) :=
  s.mode x ξ a p b * conj (s.mode x ξ a q c)

lemma rang_diff (s : Spectrum) (x : X 4) (p : JetProbe) (b : X 4)
    (q : JetProbe) (c : X 4) (a : Polar) (ξ : X 3) :
    rang s x p b q c a ξ =
      cis (s.k x ξ ⬝ᵥ (b-c)) * rang s x p 0 q 0 a ξ := by
  rw [show cis _ = wave (s.k x ξ) (b-c) from rfl, wave_sub]
  simp only [rang, Spectrum.mode, JetProbe.plane, wave_zero, one_mul, map_mul, conj_wave]
  ac_rfl

public lemma cov_rang (s : Spectrum) (x : X 4) (p : JetProbe) (b : X 4)
    (q : JetProbe) (c : X 4) :
    s.cov x p b q c = ∑ a, ∫ ξ, s.d x ξ * (2 * (rang s x p b q c a ξ).re) := rfl

/-- Stationarity of the plane covariance at fixed center. -/
public lemma cov_both (s : Spectrum) (x : X 4) (p : JetProbe) (b : X 4)
    (q : JetProbe) (c y : X 4) :
    s.cov x p (b+y) q (c+y) = s.cov x p b q c := by
  have he a ξ : rang s x p (b+y) q (c+y) a ξ = rang s x p b q c a ξ := by
    rw [rang_diff, add_sub_add_right_eq_sub, ← rang_diff]
  simp only [cov_rang, he]

/-- Amplitude for the covariance calculation, after taking out the phase. -/
def sparkler (s : Spectrum) (x : X 4) (p q : JetProbe) (a : Polar) (ξ : X 3) : ℂ :=
  s.d x ξ * rang s x p 0 q 0 a ξ

section
variable [Run]

/-- The spectral hypotheses for decaying covariance, at one event. -/
public structure Spectre (s : ℋ Spectrum) (x : ℋ (X 4)) : Prop where
  regular : Spectrum.Regular N s
  ne : Ev (x ≠ 0)
  cone : ∃ g : ℋ (Mat 4), InBank g ∧ Ev (s.k x = Ray.cov g 0)

namespace Spectre
variable {s : ℋ Spectrum} {x : ℋ (X 4)} (h : Spectre s x)
include h

lemma mode (p : JetProbe) (a : Polar) {c : ℋ ℝ} (hc : N.g.Dom (1 : ℋ ℝ) c)
    {b : ℋ (X 4)} (hb : N.g.Dom b c) {ξ : ℋ (X 3)} (hξ : N.Mag 0 ξ) :
    N.g.Sym ⊤ (fun η => s.mode x η a p b) ξ (fun _ => c) 1 := by
  have hx : N.g.Fits ⊤ (fun η => (x, η)) ξ 1 (bid x) := (Fits.const x).prodMk Fits.id
  have hk := thenSym hx (h.regular.k_sym _ h.ne ξ hξ)
  change N.g.Sym ⊤ (s.k x) ξ 1 1 at hk
  have ht := (thenSym hx (h.regular.pol_sym _ h.ne ξ hξ)).apply a
  have hw : N.g.Sym ⊤ (fun η => s.k x η ⬝ᵥ b) ξ (fun _ => 1) c :=
    Sym.sum _ fun i _ => ((hk.apply i).mul
      (Sym.const (hb.mono_left (Ev.all (norm_le_pi_norm b i))))).mono (by dominance only)
  exact symPlane (b := b) (hk.cost fun _ => hc)
    (hw.drift.reprice (fun _ => hc) (fun _ => by simpa using Dom.refl)) (ht.cost fun _ => hc) p

/-- Symbol bound on a mode pair, costing displacement size (at least 1) per derivative. -/
public lemma rang_sym (p q : JetProbe) (a : Polar) {t : ℋ ℝ} (ht : N.g.Dom (1 : ℋ ℝ) t)
    {b c : ℋ (X 4)} (hb : N.g.Dom b t) (hc : N.g.Dom c t) {ξ : ℋ (X 3)} (hξ : N.Mag 0 ξ) :
    N.g.Sym ⊤ (rang s x p b q c a) ξ (fun _ => t) 1 :=
  mulUnit (h.mode p a ht hb hξ)
    ((h.mode q a ht hc hξ).clm Complex.conjCLE.toContinuousLinearMap)

lemma sparkler_flutters (p q : JetProbe) (a : Polar) :
    ∃ R : ℋ ℝ, Flutter (sparkler s x p q a) R := by
  obtain ⟨R, hr, hr'⟩ := spectrum_shell h.regular
  have hs : Ev (∀ ξ, sparkler s x p q a ξ ≠ 0 → ξ ∈ shell R) := by
    evt [hr', h.ne] with hu hx
    exact fun ξ hξ => hu.2 x hx ξ (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hξ))
  have he : Ev (tsupport (sparkler s x p q a) ⊆ shell R) :=
    hs.mono fun hm => closure_minimal (fun _ hz => hm _ hz) (shell_compact _).isClosed
  refine ⟨R, hr'.mono And.left, hr, hs.mono (fun hm _ hz => (hm _ hz).2), ?_⟩
  intro ξ
  refine Sym.of_tsupport fun hξ => ?_
  have hx : N.Mag 0 ξ := shell_mag (hr'.mono And.left) hr (by
    evt [he, hξ] with he hξ
    exact he hξ)
  have hd := thenSym ((Fits.const x).prodMk Fits.id) (h.regular.d_sym x h.ne ξ)
  exact mulUnit (hd.clm Complex.ofRealCLM) (h.rang_sym p q a .refl .zero .zero hx)

/-- Decorrelation, by taking out the wave phase of this mode pair. -/
public theorem decay (p : JetProbe) (b : ℋ (X 4)) (q : JetProbe) (c : ℋ (X 4)) :
    N.g.Dom (s.cov x p b q c) (pause (b-c)) := by
  obtain ⟨g, hg, hk⟩ := h.cone
  simp only [cov_rang]
  refine Dom.sum _ fun a _ => ?_
  obtain ⟨_, hf⟩ := h.sparkler_flutters p q a
  have hc := hf.sound g (b-c) hg
  refine ((hc.clm Complex.reCLM).const_mul 2).congr ?_
  evt [hk, hf.gliss_integral g (b-c)] with hk hi
  rw [← Complex.reCLM.integral_comp_comm hi, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [rang_diff, gliss, sparkler, hk, mul_left_comm (cis _)]
  simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
  ring

public lemma bounded (p : JetProbe) (b : ℋ (X 4)) (q : JetProbe) (c : ℋ (X 4)) :
    N.g.Dom (s.cov x p b q c) 1 :=
  (h.decay p b q c).trans (by unfold pause; dominance only)

end Spectre
end

/-! ## Averaging this decay along a line -/

variable [Run]

/-- Fare for the line test (average fluctuation target). -/
@[expose] public def limitLine (y : X 4) := (1 + ‖y‖) ^ (-0.1 : ℝ)

/-- A cross covariance with decay at affine separation, allowing a finite-precision
error. Gain in the average by excluding a short interval around the closest approach. -/
public lemma cross_bound {f : ℋ (ℝ → ℝ)} (x y : ℋ (X 4)) {g : ℋ (ℝ → ℝ)}
    (hg : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc 0 1) → N.g.Dom (g t) (pause (x - t • y)))
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc 0 1) → N.g.Dom (f t - g t) ((limitLine y)^2)) :
    N.g.Dom (∫ t in (0 : ℝ)..1, |f t|) ((limitLine y)^2) := by
  obtain ⟨u, hu⟩ := Ev.exists_iff.mp (Ev.all (isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (f := fun t => ‖x - t • y‖) (by fun_prop)))
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine split_dom measurableSet_Icc (by simp)
    (.all (isCompact_closedBall u ((limitLine y)^2)).measure_lt_top) ?_ ?_
  · simp only [Real.volume_real_closedBall (sq_nonneg _)]
    dominance only
  intro t ht
  have add {a : ℋ ℝ} (hl : N.g.Dom ((limitLine y)^2) a)
      (hp : N.g.Dom (pause (x - t • y)) a) : N.g.Dom |f t| a := by
    simpa using (((hf t ht).trans hl).add ((hg t ht).trans hp)).abs_left
  refine ⟨add (by unfold limitLine; dominance only) (by unfold pause; dominance only),
    fun hn => add .refl ?_⟩
  have he : Ev (‖(t-u) • y‖ ≤ ‖x - t • y‖ + ‖x - t • y‖) := by
    evt [ht, hu] with ht hu
    rw [sub_smul, ← sub_sub_sub_cancel_left _ _ x]
    exact norm_sub_le_of_le (hu.2 ht) le_rfl
  have hp : Ev ((limitLine y)^2 < ‖t-u‖) := hn.mono fun h => lt_of_not_ge h
  unfold pause limitLine at *
  dominance only [hp, he]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov
