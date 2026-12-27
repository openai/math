module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.AtomicLog
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.NormalForm


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open Complex (I)

variable {f g : ℂ → ℝ} {z : ℂ} {s : Set ℂ} {F : ℂ → ℂ}

/-- Twice the Wirtinger derivative. -/
def twPartial (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  fderiv ℝ f z 1 - I * fderiv ℝ f z I

/-- Logarithmic derivative of a potential. -/
def Q (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  if residue f z = 0 then twPartial (regular f) z else 0

lemma twPartial_congr (he : f =ᶠ[𝓝 z] g) : twPartial f z = twPartial g z := by
  rw [twPartial, twPartial, he.fderiv_eq]

lemma twPartial_add (hf : HarmonicAt f z) (hg : HarmonicAt g z) :
    twPartial (f+g) z = twPartial f z + twPartial g z := by
  simp [twPartial, fderiv_add (hf.1.differentiableAt two_ne_zero) (hg.1.differentiableAt two_ne_zero)]
  ring

lemma twPartial_smul (hf : HarmonicAt f z) (r : ℝ) :
    twPartial (r • f) z = r * twPartial f z := by
  simp [twPartial, fderiv_const_smul (hf.1.differentiableAt two_ne_zero)]
  ring

lemma twPartial_const (r : ℝ) (z : ℂ) : twPartial (fun _ => r) z = 0 := by
  simp [twPartial]

lemma twPartial_bound (f : ℂ → ℝ) (z : ℂ) :
    ‖twPartial f z‖ ≤ 2 * ‖fderiv ℝ f z‖ := by
  rw [twPartial, two_mul]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · simpa using (fderiv ℝ f z).le_opNorm (1:ℂ)
  · simpa using (fderiv ℝ f z).le_opNorm I

lemma twPartial_eq_deriv {a : ℂ} (hF : HasDerivAt F a z) :
    twPartial (fun w => (F w).re) z = a := by
  change twPartial (Complex.reCLM ∘ F) z = a
  rw [twPartial, (Complex.reCLM.hasFDerivAt.comp z
      (hF.hasFDerivAt.restrictScalars ℝ)).fderiv]
  apply Complex.ext <;> simp

lemma twPartial_log_norm (hF : DifferentiableAt ℂ F z) (hz : F z ≠ 0) :
    twPartial (fun w => log ‖F w‖) z = logDeriv F z := by
  let G (w : ℂ) := Complex.log (F w / F z) + Complex.log (F z)
  have hG : HasDerivAt G (logDeriv F z) z := by
    apply HasDerivAt.add_const
    simpa [div_self hz, logDeriv] using
      ((hF.hasDerivAt.div_const (F z)).clog (by simp [div_self hz]))
  rw [← twPartial_eq_deriv hG]
  apply twPartial_congr
  filter_upwards [hF.continuousAt.eventually_ne hz] with w hw
  simp only [G, Complex.add_re, Complex.log_re, norm_div, log_div
    (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hz), sub_add_cancel]

lemma Q_of_harmonic (hg : HarmonicAt g z) (he : f =ᶠ[𝓝 z ⊓ ae volume] g) :
    Q f z = twPartial g z := by
  obtain ⟨hf,hr,_⟩ := AtomicAt.of_harmonic_eq hg he
  rw [Q, _root_.ite_eq_left hr]
  exact twPartial_congr (harmonic_eq_of_germ (hf.harmonic_regular_iff.mpr hr)
    hg (hf.germ_regular.symm.trans he))

lemma Q_of_zero (hr : residue f z = 0) :
    Q f z = twPartial (regular f) z := by rw [Q, _root_.ite_eq_left hr]

lemma Q_of_ne (hr : residue f z ≠ 0) : Q f z = 0 := by rw [Q, _root_.ite_eq_right hr]

lemma Q_eq_logDeriv (hF : AnalyticAt ℂ F z) (hz : F z ≠ 0)
    (he : f =ᶠ[𝓝 z ⊓ ae volume] fun w => log ‖F w‖) : Q f z = logDeriv F z :=
  (Q_of_harmonic (hF.harmonicAt_log_norm hz) he).trans
    (twPartial_log_norm hF.differentiableAt hz)

lemma twPartial_log_norm_sub {w : ℂ} (hne : w ≠ z) :
    twPartial (fun v => log ‖v - z‖) w = 1/(w-z) := by
  simp [twPartial_log_norm (F := fun v => v - z) (by fun_prop) (sub_ne_zero.mpr hne), logDeriv]

lemma Q_parts (hf : AtomicAt f z) :
    ∃ H, AnalyticAt ℂ H z ∧
      Q f =ᶠ[𝓝[≠] z] fun w => residue f z / (w - z) + H w := by
  obtain ⟨g,hg,_,he⟩ := hf.exists_model
  obtain ⟨t,hz,ht,he⟩ := germ_iff.mp he
  refine ⟨twPartial g, HarmonicAt.analyticAt_complex_partial hg, ?_⟩
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [hg.eventually, ht.mem_nhds hz] with w hg hw hne
  have hl : HarmonicAt (fun v => log ‖v-z‖) w :=
    (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.mpr hne)
  have hs := hl.const_smul (c := residue f z)
  rw [Q_of_harmonic (hs.add hg) (he.germ ht hw), twPartial_add hs hg,
    twPartial_smul hl, twPartial_log_norm_sub hne, mul_one_div]

lemma Q_tendsto (hf : AtomicAt f z) :
    Tendsto (fun w => (w-z) * Q f w) (𝓝[≠] z) (𝓝 (residue f z : ℂ)) := by
  obtain ⟨H,hH,he⟩ := Q_parts hf
  have ht := ((tendsto_id (x := 𝓝 z)).sub_const z |>.mul hH.continuousAt.tendsto)
    |>.const_add (residue f z : ℂ)
  rw [sub_self, zero_mul, add_zero] at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [he, self_mem_nhdsWithin] with w he hw
  rw [id_eq, he, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hw)]

lemma Q_analyticAt_iff (hf : AtomicAt f z) :
    AnalyticAt ℂ (Q f) z ↔ residue f z = 0 := by
  constructor
  · intro h
    have ht : Tendsto (fun w => (w-z) * Q f w) (𝓝[≠] z) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 z)).sub_const z |>.mul h.continuousAt.tendsto)
        |>.mono_left nhdsWithin_le_nhds
    exact_mod_cast tendsto_nhds_unique (Q_tendsto hf) ht
  · intro hr
    apply (analyticAt_congr ?_).mpr
      (HarmonicAt.analyticAt_complex_partial (hf.harmonic_regular_iff.mpr hr))
    filter_upwards [eventually_nhdsWithin_iff.mp hf.eventually_residue] with w hw
    by_cases he : w = z
    · subst w; exact Q_of_zero hr
    exact Q_of_zero (hw he)

lemma Q_meromorphicAt (hf : AtomicAt f z) : MeromorphicAt (Q f) z := by
  obtain ⟨H,hH,he⟩ := Q_parts hf
  apply MeromorphicAt.congr _ he.symm
  apply MeromorphicAt.add _ hH.meromorphicAt
  fun_prop

lemma Q_order (hf : AtomicAt f z) (hr : residue f z ≠ 0) :
    meromorphicOrderAt (Q f) z = ((-1 : ℤ) : WithTop ℤ) := by
  obtain ⟨H,hH,he⟩ := Q_parts hf
  rw [meromorphicOrderAt_eq_int_iff (Q_meromorphicAt hf)]
  refine ⟨fun w => residue f z + (w-z) * H w, by fun_prop, by simpa, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with w he hw
  have : w-z ≠ 0 := sub_ne_zero.mpr hw
  rw [he, zpow_neg, zpow_one, smul_eq_mul]
  field_simp

lemma Q_meromorphicNFAt (hf : AtomicAt f z) : MeromorphicNFAt (Q f) z := by
  by_cases hr : residue f z = 0
  · exact ((Q_analyticAt_iff hf).mpr hr).meromorphicNFAt
  · exact meromorphicNFAt_iff_analyticAt_or.mpr
      (.inr ⟨Q_meromorphicAt hf, by rw [Q_order hf hr]; norm_cast, Q_of_ne hr⟩)

lemma Q_pole_iff (hf : AtomicAt f z) :
    meromorphicOrderAt (Q f) z < 0 ↔ residue f z ≠ 0 := by
  rw [← not_le, (Q_meromorphicNFAt hf).meromorphicOrderAt_nonneg_iff_analyticAt,
    Q_analyticAt_iff hf]

lemma Q_meromorphicOn (hf : AtomicOn f s) : MeromorphicOn (Q f) s :=
  fun z hz => Q_meromorphicAt (hf z hz)

lemma Q_meromorphic (hf : Atomic f) : Meromorphic (Q f) :=
  fun z => Q_meromorphicAt (hf.at_point z)

lemma Q_congr (hf : AtomicAt f z) (he : f =ᶠ[𝓝 z ⊓ ae volume] g) : Q f z = Q g z := by
  obtain ⟨hg,hr,_⟩ := hf.congr_all he
  by_cases hz : residue f z = 0
  · exact (Q_of_zero hz).trans (Q_of_harmonic (hf.harmonic_regular_iff.mpr hz)
      (he.symm.trans hf.germ_regular)).symm
  · rw [Q_of_ne hz, Q_of_ne (hr ▸ hz)]

lemma Q_add (hf : AtomicAt f z) (hg : AtomicAt g z)
    (hr : residue f z = 0) (hr' : residue g z = 0) :
    Q (f+g) z = Q f z + Q g z := by
  have hh := hf.harmonic_regular_iff.mpr hr
  have hh' := hg.harmonic_regular_iff.mpr hr'
  rw [Q_of_harmonic (hh.add hh') (hf.germ_regular.add hg.germ_regular),
    Q_of_zero hr, Q_of_zero hr', twPartial_add hh hh']

lemma Q_smul (hf : AtomicAt f z) (hr : residue f z = 0) (r : ℝ) :
    Q (r • f) z = r * Q f z := by
  have hh := hf.harmonic_regular_iff.mpr hr
  rw [Q_of_harmonic (f := r • f) (hh.const_smul (c := r))
    (hf.germ_regular.mono fun _ he => congrArg (r • ·) he), Q_of_zero hr,
    twPartial_smul hh]

lemma Q_zero (z : ℂ) : Q 0 z = 0 :=
  (Q_of_harmonic (harmonicAt_const 0) EventuallyEq.rfl).trans (twPartial_const ..)

lemma Q_sum {ι : Type*} {S : Finset ι} {f : ι → ℂ → ℝ}
    (hf : ∀ i ∈ S, AtomicAt (f i) z) (hr : ∀ i ∈ S, residue (f i) z = 0) :
    Q (∑ i ∈ S, f i) z = ∑ i ∈ S, Q (f i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Q_zero]
  | @insert i S hi ih =>
    rw [Finset.forall_mem_insert] at hf hr
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Q_add hf.1 (AtomicAt.sum hf.2)
      hr.1 (by rw [AtomicAt.residue_sum hf.2]; exact Finset.sum_eq_zero hr.2),
      ih hf.2 hr.2]

end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
