module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.Harmonic.Analytic

/-! # Potentials with discrete curvature: local structure -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential

variable {f g h k : ℂ → ℝ} {s t : Set ℂ} {z : ℂ} {a b : ℝ}

lemma nhds_ae_neBot (z : ℂ) : (𝓝 z ⊓ ae volume).NeBot := by
  rw [inf_neBot_iff]
  intro s hs t ht
  by_contra he
  have hst : s ⊆ tᶜ := fun _ hw hw' => he ⟨_, hw, hw'⟩
  exact (volume.measure_pos_of_mem_nhds hs).ne' (measure_mono_null hst ht)

lemma nhds_ae_le_nhdsNE (z : ℂ) : (𝓝 z ⊓ ae volume) ≤ 𝓝[≠] z := by
  apply le_inf inf_le_left (inf_le_right.trans (le_principal_iff.mpr ?_))
  change volume ({z}ᶜ)ᶜ = 0
  simp

lemma tendsto_log_norm_sub_bot (z : ℂ) :
    Tendsto (fun w : ℂ => log ‖w - z‖) (𝓝[≠] z) atBot := by
  apply tendsto_log_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using (tendsto_id (x := 𝓝 z) |>.sub_const z).norm
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hw)

private lemma tendsto_div_log {l : Filter ℂ} (hl : l ≤ 𝓝[≠] z)
    (h : Tendsto (fun w => f w - a * log ‖w - z‖) l (𝓝 b)) :
    Tendsto (fun w => f w / log ‖w - z‖) l (𝓝 a) := by
  have h' := (tendsto_log_norm_sub_bot z).mono_left hl
  have h'' := (h.div_atBot h').add_const a
  rw [zero_add] at h''
  apply h''.congr'
  filter_upwards [h'.eventually (eventually_lt_atBot 0)] with w hw
  rw [sub_div, mul_div_cancel_right₀ _ hw.ne, sub_add_cancel]

namespace AtomicAt

lemma exists_model (hf : AtomicAt f z) :
    ∃ h, HarmonicAt h z ∧ h z = regular f z ∧
      f =ᶠ[𝓝 z ⊓ ae volume] fun w => residue f z * log ‖w - z‖ + h w := by
  rw [residue, regular, _root_.dite_eq_left hf, _root_.dite_eq_left hf]
  exact ⟨_, hf.choose_spec.choose_spec.1, rfl, hf.choose_spec.choose_spec.2⟩

lemma tendsto_regular (hf : AtomicAt f z) :
    Tendsto (fun w => f w - residue f z * log ‖w - z‖) (𝓝 z ⊓ ae volume)
      (𝓝 (regular f z)) := by
  obtain ⟨h, hh, hz, he⟩ := hf.exists_model
  rw [← hz]
  apply (hh.1.continuousAt.tendsto.mono_left inf_le_left).congr'
  filter_upwards [he] with w hw
  rw [hw, add_sub_cancel_left]

lemma eq_of_tendsto (hf : AtomicAt f z)
    {l : Filter ℂ} [l.NeBot] (hl : l ≤ 𝓝 z ⊓ ae volume)
    (h : Tendsto (fun w => f w - a * log ‖w - z‖) l (𝓝 b)) :
    residue f z = a ∧ regular f z = b := by
  have h' := hf.tendsto_regular.mono_left hl
  have hl' := hl.trans (nhds_ae_le_nhdsNE z)
  obtain rfl := tendsto_nhds_unique (tendsto_div_log hl' h') (tendsto_div_log hl' h)
  exact ⟨rfl, tendsto_nhds_unique h' h⟩

lemma eq_of_tendsto_ae (hf : AtomicAt f z)
    (h : Tendsto (fun w => f w - a * log ‖w - z‖) (𝓝 z ⊓ ae volume) (𝓝 b)) :
    residue f z = a ∧ regular f z = b :=
  letI := nhds_ae_neBot z
  hf.eq_of_tendsto le_rfl h

lemma of_model (hh : HarmonicAt h z)
    (he : f =ᶠ[𝓝 z ⊓ ae volume] fun w => a * log ‖w - z‖ + h w) :
    AtomicAt f z ∧ residue f z = a ∧ regular f z = h z := by
  have hf : AtomicAt f z := ⟨a, h, hh, he⟩
  refine ⟨hf, hf.eq_of_tendsto_ae ?_⟩
  apply (hh.1.continuousAt.tendsto.mono_left inf_le_left).congr'
  filter_upwards [he] with w hw
  rw [hw, add_sub_cancel_left]

lemma of_harmonic_eq (hh : HarmonicAt h z) (he : f =ᶠ[𝓝 z ⊓ ae volume] h) :
    AtomicAt f z ∧ residue f z = 0 ∧ regular f z = h z :=
  of_model hh (by simpa)

lemma of_harmonic (hf : HarmonicAt f z) : AtomicAt f z :=
  (of_harmonic_eq hf EventuallyEq.rfl).1

lemma congr_all (hf : AtomicAt f z) (he : f =ᶠ[𝓝 z ⊓ ae volume] g) :
    AtomicAt g z ∧ residue f z = residue g z ∧ regular f z = regular g z := by
  obtain ⟨h, hh, hz, hf⟩ := hf.exists_model
  obtain ⟨hg, h₁, h₂⟩ := of_model hh (he.symm.trans hf)
  exact ⟨hg, h₁.symm, (h₂.trans hz).symm⟩

lemma congr (hf : AtomicAt f z) (he : f =ᶠ[𝓝 z ⊓ ae volume] g) : AtomicAt g z :=
  (hf.congr_all he).1

lemma add_all (hf : AtomicAt f z) (hg : AtomicAt g z) :
    AtomicAt (f + g) z ∧ residue (f+g) z = residue f z + residue g z ∧
      regular (f+g) z = regular f z + regular g z := by
  obtain ⟨h, hh, hz, hf⟩ := hf.exists_model
  obtain ⟨k, hk, kz, hg⟩ := hg.exists_model
  rw [← hz, ← kz]
  apply of_model (hh.add hk)
  filter_upwards [hf, hg] with w hw hw'
  rw [Pi.add_apply, Pi.add_apply, hw, hw', add_mul]
  abel

lemma smul_all (hf : AtomicAt f z) (r : ℝ) :
    AtomicAt (r • f) z ∧ residue (r • f) z = r * residue f z ∧
      regular (r • f) z = r * regular f z := by
  obtain ⟨h, hh, hz, hf⟩ := hf.exists_model
  rw [← hz]
  apply of_model (hh.const_smul (c := r))
  filter_upwards [hf] with w hw
  simp only [Pi.smul_apply, smul_eq_mul, hw]
  ring

lemma neg_all (hf : AtomicAt f z) :
    AtomicAt (-f) z ∧ residue (-f) z = -residue f z ∧ regular (-f) z = -regular f z := by
  simpa using hf.smul_all (-1)

lemma sub_all (hf : AtomicAt f z) (hg : AtomicAt g z) :
    AtomicAt (f - g) z ∧ residue (f-g) z = residue f z - residue g z ∧
      regular (f-g) z = regular f z - regular g z := by
  obtain ⟨hn, h₁, h₂⟩ := hg.neg_all
  simpa only [sub_eq_add_neg, h₁, h₂] using hf.add_all hn

lemma zero_all : AtomicAt 0 z ∧ residue 0 z = 0 ∧ regular 0 z = 0 :=
  of_harmonic_eq (harmonicAt_const 0) EventuallyEq.rfl

lemma sum_all {ι : Type*} {F : ι → ℂ → ℝ} {I : Finset ι} (hf : ∀ i ∈ I, AtomicAt (F i) z) :
    AtomicAt (∑ i ∈ I, F i) z ∧
      residue (∑ i ∈ I, F i) z = ∑ i ∈ I, residue (F i) z ∧
      regular (∑ i ∈ I, F i) z = ∑ i ∈ I, regular (F i) z := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (zero_all (z := z))
  | @insert i I hi ih =>
    rw [Finset.forall_mem_insert] at hf
    obtain ⟨h, h₁, h₂⟩ := ih hf.2
    simpa only [Finset.sum_insert hi, h₁, h₂] using hf.1.add_all h

lemma zero :
    AtomicAt 0 z :=
  (zero_all).1

lemma residue_zero :
    residue 0 z = 0 :=
  (zero_all).2.1

lemma regular_zero :
    regular 0 z = 0 :=
  (zero_all).2.2

lemma add (hf : AtomicAt f z) (hg : AtomicAt g z) :
    AtomicAt (f + g) z :=
  (hf.add_all hg).1

lemma residue_add (hf : AtomicAt f z) (hg : AtomicAt g z) :
    residue (f + g) z = residue f z + residue g z :=
  (hf.add_all hg).2.1

lemma regular_add (hf : AtomicAt f z) (hg : AtomicAt g z) :
    regular (f + g) z = regular f z + regular g z :=
  (hf.add_all hg).2.2

lemma neg (hf : AtomicAt f z) :
    AtomicAt (-f) z :=
  (hf.neg_all).1

lemma residue_neg (hf : AtomicAt f z) :
    residue (-f) z = -residue f z :=
  (hf.neg_all).2.1

lemma regular_neg (hf : AtomicAt f z) :
    regular (-f) z = -regular f z :=
  (hf.neg_all).2.2

lemma sub (hf : AtomicAt f z) (hg : AtomicAt g z) :
    AtomicAt (f - g) z :=
  (hf.sub_all hg).1

lemma residue_sub (hf : AtomicAt f z) (hg : AtomicAt g z) :
    residue (f - g) z = residue f z - residue g z :=
  (hf.sub_all hg).2.1

lemma regular_sub (hf : AtomicAt f z) (hg : AtomicAt g z) :
    regular (f - g) z = regular f z - regular g z :=
  (hf.sub_all hg).2.2

lemma smul (hf : AtomicAt f z) (r : ℝ) :
    AtomicAt (r • f) z :=
  (hf.smul_all r).1

lemma residue_smul (hf : AtomicAt f z) (r : ℝ) :
    residue (r • f) z = r * residue f z :=
  (hf.smul_all r).2.1

lemma regular_smul (hf : AtomicAt f z) (r : ℝ) :
    regular (r • f) z = r * regular f z :=
  (hf.smul_all r).2.2

lemma sum {ι : Type*} {F : ι → ℂ → ℝ} {I : Finset ι}
    (hf : ∀ i ∈ I, AtomicAt (F i) z) :
    AtomicAt (∑ i ∈ I, F i) z :=
  (sum_all hf).1

lemma residue_sum {ι : Type*} {F : ι → ℂ → ℝ} {I : Finset ι}
    (hf : ∀ i ∈ I, AtomicAt (F i) z) :
    residue (∑ i ∈ I, F i) z = ∑ i ∈ I, residue (F i) z :=
  (sum_all hf).2.1

lemma regular_sum {ι : Type*} {F : ι → ℂ → ℝ} {I : Finset ι}
    (hf : ∀ i ∈ I, AtomicAt (F i) z) :
    regular (∑ i ∈ I, F i) z = ∑ i ∈ I, regular (F i) z :=
  (sum_all hf).2.2

lemma eventually_model (hh : HarmonicAt h z)
    (he : f =ᶠ[𝓝 z ⊓ ae volume] fun w => a * log ‖w - z‖ + h w) :
    ∀ᶠ w in 𝓝 z, AtomicAt f w ∧ (w ≠ z → residue f w = 0) ∧
      regular f w = a * log ‖w - z‖ + h w := by
  obtain ⟨s, hz, hs, hfg⟩ := germ_iff.mp he
  filter_upwards [hs.mem_nhds hz, hh.eventually] with w hw hh'
  by_cases hne : w = z
  · subst w
    obtain ⟨hf, -, hr⟩ := of_model hh he
    simp [hf, hr]
  · have hl : HarmonicAt (fun w => log ‖w - z‖) w :=
      (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.mpr hne)
    obtain ⟨hf, ha, hr⟩ :=
      of_harmonic_eq ((hl.const_smul (c := a)).add hh') (hfg.germ hs hw)
    exact ⟨hf, fun _ => ha, hr⟩

lemma eventually (hf : AtomicAt f z) : ∀ᶠ w in 𝓝 z, AtomicAt f w := by
  obtain ⟨_, hh, -, he⟩ := hf.exists_model
  exact (eventually_model hh he).mono fun _ hw => hw.1

lemma eventually_residue (hf : AtomicAt f z) :
    ∀ᶠ w in 𝓝[≠] z, residue f w = 0 := by
  obtain ⟨_, hh, -, he⟩ := hf.exists_model
  exact eventually_nhdsWithin_iff.mpr ((eventually_model hh he).mono fun _ hw => hw.2.1)

lemma germ_regular (hf : AtomicAt f z) : f =ᶠ[𝓝 z ⊓ ae volume] regular f := by
  obtain ⟨_, hh, -, he⟩ := hf.exists_model
  exact he.trans (((eventually_model hh he).mono fun _ hw => hw.2.2.symm).filter_mono inf_le_left)

/-- After regularization, the local decomposition holds pointwise (using
the convention log(0) = 0). -/
lemma harmonic_regular_sub (hf : AtomicAt f z) :
    HarmonicAt (fun w => regular f w - residue f z * log ‖w - z‖) z := by
  obtain ⟨_, hh, -, he⟩ := hf.exists_model
  refine (harmonicAt_congr_nhds ?_).mpr hh
  filter_upwards [eventually_model hh he] with w hw
  rw [hw.2.2, add_sub_cancel_left]

lemma harmonic_regular_iff (hf : AtomicAt f z) :
    HarmonicAt (regular f) z ↔ residue f z = 0 := by
  constructor
  · intro h
    exact (of_harmonic_eq h hf.germ_regular).2.1
  · intro h
    simpa [h] using hf.harmonic_regular_sub

lemma log_norm_sub : AtomicAt (fun w => log ‖w - z‖) z ∧
    residue (fun w => log ‖w - z‖) z = 1 ∧ regular (fun w => log ‖w - z‖) z = 0 :=
  of_model (harmonicAt_const 0) (by simp)

end AtomicAt

lemma harmonic_eq_of_germ (hf : HarmonicAt f z) (hg : HarmonicAt g z)
    (he : f =ᶠ[𝓝 z ⊓ ae volume] g) : f =ᶠ[𝓝 z] g := by
  obtain ⟨s, hz, hs, he⟩ := germ_iff.mp he
  filter_upwards [hf.eventually, hg.eventually, hs.mem_nhds hz] with w hf hg hw
  exact ((AtomicAt.of_harmonic_eq hf EventuallyEq.rfl).2.2.symm.trans
    (AtomicAt.of_harmonic_eq hg (he.germ hs hw)).2.2)

namespace AtomicOn

lemma mono (hf : AtomicOn f s) (hts : t ⊆ s) : AtomicOn f t :=
  fun z hz => hf z (hts hz)

lemma congr (hf : AtomicOn f s) (hs : IsOpen s) (he : AEOn f g s) : AtomicOn g s :=
  fun z hz => (hf z hz).congr (he.germ hs hz)

lemma residue_congr (hf : AtomicOn f s) (hs : IsOpen s) (he : AEOn f g s) :
    EqOn (residue f) (residue g) s :=
  fun z hz => ((hf z hz).congr_all (he.germ hs hz)).2.1

lemma regular_congr (hf : AtomicOn f s) (hs : IsOpen s) (he : AEOn f g s) :
    EqOn (regular f) (regular g) s :=
  fun z hz => ((hf z hz).congr_all (he.germ hs hz)).2.2

lemma ae_regular (hf : AtomicOn f s) (hs : IsOpen s) : AEOn f (regular f) s :=
  .of_germ hs fun z hz => (hf z hz).germ_regular

lemma zero :
    AtomicOn 0 s :=
  fun _ _ => .zero

lemma add (hf : AtomicOn f s) (hg : AtomicOn g s) :
    AtomicOn (f + g) s :=
  fun z hz => (hf z hz).add (hg z hz)

lemma neg (hf : AtomicOn f s) :
    AtomicOn (-f) s :=
  fun z hz => (hf z hz).neg

lemma sub (hf : AtomicOn f s) (hg : AtomicOn g s) :
    AtomicOn (f - g) s :=
  fun z hz => (hf z hz).sub (hg z hz)

lemma smul (hf : AtomicOn f s) (r : ℝ) :
    AtomicOn (r • f) s :=
  fun z hz => (hf z hz).smul r

lemma sum {ι : Type*} {F : ι → ℂ → ℝ} {I : Finset ι}
    (hf : ∀ i ∈ I, AtomicOn (F i) s) :
    AtomicOn (∑ i ∈ I, F i) s :=
  fun z hz => .sum fun i hi => hf i hi z hz

lemma codiscrete_residue (hf : AtomicOn f s) :
    (support (residue f))ᶜ ∈ codiscreteWithin s := by
  rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
  intro z hz
  filter_upwards [(hf z hz).eventually_residue] with w hw
  exact .inl (not_not.mpr hw)

lemma finite_residues (hf : AtomicOn f s) (ht : IsCompact t) (hts : t ⊆ s) :
    (t ∩ support (residue f)).Finite := by
  simpa using ht.finite_sdiff_of_mem_codiscreteWithin (hf.mono hts).codiscrete_residue

lemma open_sdiff_support (hf : AtomicOn f s) (hs : IsOpen s) :
    IsOpen (s \ support (residue f)) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  filter_upwards [hs.mem_nhds hz.1, eventually_nhdsWithin_iff.mp (hf z hz.1).eventually_residue]
    with w hw hr
  by_cases he : w = z
  · exact he.symm ▸ hz
  · exact ⟨hw, not_not.mpr (hr he)⟩

lemma of_harmonic (hf : HarmonicOnNhd f s) : AtomicOn f s :=
  fun z hz => .of_harmonic (hf z hz)

lemma harmonic_regular (hf : AtomicOn f s) (hr : ∀ z ∈ s, residue f z = 0) :
    HarmonicOnNhd (regular f) s :=
  fun z hz => (hf z hz).harmonic_regular_iff.mpr (hr z hz)

lemma hasHarmonicRep (hf : AtomicOn f s) (hs : IsOpen s) (hr : ∀ z ∈ s, residue f z = 0) :
    HasHarmonicRep f s := ⟨_, hf.harmonic_regular hr, hf.ae_regular hs⟩

lemma regular_identity_zero (hf : AtomicOn f s) (hs : IsPreconnected s) (hz : z ∈ s)
    (he : regular f =ᶠ[𝓝 z] 0) : ∀ x ∈ s, regular f =ᶠ[𝓝 x] 0 := by
  let u := {x | regular f =ᶠ[𝓝 x] 0}
  suffices s ⊆ u from fun _ hx => this hx
  apply hs.subset_of_closure_inter_subset _ ⟨z, hz, he⟩
  · rintro x ⟨hu, hx⟩
    by_contra hn
    have hfreq := mem_closure_iff_frequently.mp hu
    have hr : residue f x = 0 := by
      have ht := (hf x hx).harmonic_regular_sub.1.continuousAt.tendsto
      have ht' := tendsto_div_log le_rfl (ht.mono_left nhdsWithin_le_nhds)
      apply tendsto_nhds_unique_of_frequently_eq ht' tendsto_const_nhds
      rw [frequently_nhdsWithin_iff]
      apply hfreq.mono
      intro y (hy : regular f =ᶠ[𝓝 y] 0)
      exact ⟨by simp [hy.self_of_nhds], fun h => hn (show x ∈ u from (show y = x from h) ▸ hy)⟩
    have hh := (hf x hx).harmonic_regular_iff.mpr hr
    obtain ⟨r, hr, Hb⟩ := Metric.mem_nhds_iff.mp hh.eventually
    have ha : AnalyticOnNhd ℝ (regular f) (ball x r) := fun y hy => HarmonicAt.analyticAt (Hb hy)
    obtain ⟨y, he, hy⟩ := (hfreq.and_eventually (ball_mem_nhds x hr)).exists
    have He : EqOn (regular f) 0 (ball x r) :=
      ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball x r).isPreconnected hy he
    exact hn (show regular f =ᶠ[𝓝 x] 0 from
      mem_of_superset (ball_mem_nhds x hr) fun _ hw => He hw)
  · rw [isOpen_iff_mem_nhds]
    exact fun x hx => eventually_eventually_nhds.mpr hx

lemma identity_germ (hf : AtomicOn f s) (hg : AtomicOn g s) (hs : IsOpen s)
    (hc : IsPreconnected s) (hz : z ∈ s) (he : f =ᶠ[𝓝 z ⊓ ae volume] g) :
    AEOn f g s := by
  obtain ⟨t, hzt, ht, he⟩ := germ_iff.mp he
  have h : regular (f - g) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hs.mem_nhds hz, ht.mem_nhds hzt] with w hw hwt
    rw [(hf w hw).regular_sub (hg w hw), ((hf w hw).congr_all (he.germ ht hwt)).2.2,
      sub_self, Pi.zero_apply]
  refine (hf.ae_regular hs).trans ((AEOn.of_eqOn hs ?_).trans (hg.ae_regular hs).symm)
  intro w hw
  have he := ((hf.sub hg).regular_identity_zero hc hz h w hw).self_of_nhds
  rwa [(hf w hw).regular_sub (hg w hw), Pi.zero_apply, sub_eq_zero] at he

lemma identity (hf : AtomicOn f s) (hg : AtomicOn g s)
    (hs : IsOpen s) (hc : IsPreconnected s) (ht : IsOpen t)
    (hts : (s ∩ t).Nonempty) (he : AEOn f g t) : AEOn f g s := by
  obtain ⟨_, hz, hzt⟩ := hts
  exact hf.identity_germ hg hs hc hz (he.germ ht hzt)

end AtomicOn

namespace HasHarmonicRep

lemma mono (hf : HasHarmonicRep f s) (hts : t ⊆ s) : HasHarmonicRep f t := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨g, fun z hz => hg z (hts hz), he.mono hts⟩

lemma congr (hf : HasHarmonicRep f s) (he : AEOn f g s) : HasHarmonicRep g s := by
  obtain ⟨h, hh, hf⟩ := hf
  exact ⟨h, hh, he.symm.trans hf⟩

lemma of_harmonic (hf : HarmonicOnNhd f s) : HasHarmonicRep f s :=
  ⟨f, hf, .refl ..⟩

lemma zero : HasHarmonicRep 0 s :=
  of_harmonic (fun _ _ => harmonicAt_const 0)

lemma add (hf : HasHarmonicRep f s) (hg : HasHarmonicRep g s) :
    HasHarmonicRep (f + g) s := by
  obtain ⟨h, hh, hf⟩ := hf
  obtain ⟨k, hk, hg⟩ := hg
  exact ⟨_, hh.add hk, hf.add hg⟩

lemma sub (hf : HasHarmonicRep f s) (hg : HasHarmonicRep g s) :
    HasHarmonicRep (f - g) s := by
  obtain ⟨h, hh, hf⟩ := hf
  obtain ⟨k, hk, hg⟩ := hg
  exact ⟨_, hh.sub hk, hf.sub hg⟩

lemma smul (hf : HasHarmonicRep f s) (r : ℝ) : HasHarmonicRep (r • f) s := by
  obtain ⟨h, hh, hf⟩ := hf
  exact ⟨r • h, hh.const_smul, Eventually.mono hf fun _ he => congrArg (r • ·) he⟩

lemma neg (hf : HasHarmonicRep f s) : HasHarmonicRep (-f) s := by
  simpa using hf.smul (-1)

lemma atomic (hf : HasHarmonicRep f s) (hs : IsOpen s) : AtomicOn f s := by
  obtain ⟨h, hh, hf⟩ := hf
  exact (AtomicOn.of_harmonic hh).congr hs hf.symm

lemma residue_zero (hf : HasHarmonicRep f s) (hs : IsOpen s) :
    ∀ z ∈ s, residue f z = 0 := by
  obtain ⟨h, hh, hf⟩ := hf
  exact fun z hz => (AtomicAt.of_harmonic_eq (hh z hz) (hf.germ hs hz)).2.1

lemma harmonic_regular (hf : HasHarmonicRep f s) (hs : IsOpen s) :
    HarmonicOnNhd (regular f) s :=
  (hf.atomic hs).harmonic_regular (hf.residue_zero hs)

lemma ae_regular (hf : HasHarmonicRep f s) (hs : IsOpen s) : AEOn f (regular f) s :=
  (hf.atomic hs).ae_regular hs

end HasHarmonicRep

lemma atomic_log_norm_sub (z : ℂ) : Atomic (fun w => log ‖w - z‖) := by
  intro w _
  by_cases he : w = z
  · subst w
    exact AtomicAt.log_norm_sub.1
  exact .of_harmonic ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
    (sub_ne_zero.mpr he))

lemma Atomic.at_point (hf : Atomic f) (z : ℂ) : AtomicAt f z := hf z (mem_univ _)

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
