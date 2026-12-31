module

public import OAI.Analysis.Calculus.JointSpatial.DifferentiationUnderIntegral
public import OAI.Analysis.Calculus.RightDerivative.Calculus
public import OAI.Analysis.Calculus.JetBounds.Derivative

/-!
# Smooth families with time dependence

`CxBOn f I S` augments the joint continuity of all spatial derivatives on a
cylinder `I × S` with bounds uniform in the parameter on each compact subset
of space. `CxROn` uses the `TimeR` topology on time.

For a sufficiently regular right-hand side `g`, differentiation in space
propagates through the equation `∂ₜ f = g`. Time derivatives may be from
the right. We differentiate the integral equation under the integral sign.

We conclude with `Calculus.JointSpatial.SpatialContDiffOn.joint_succ`, upgrading separate to joint regularity.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public section

namespace JointSpatial

open Set Filter
open scoped Topology ContDiff FastNormed

section
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Uniform bounds on compact sets -/

section Bounds

variable {T G : Type*} [TopologicalSpace T]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Joint continuity and compact-uniform bounds, through all spatial derivatives. -/
structure CxBOn (f : T → E → F) (I : Set T) (S : Set E) : Prop where
  cx : SpatialContDiffOn ∞ f (I ×ˢ S)
  jets : ∀ ⦃K⦄, K ⊆ S → IsCompact K → ∀ k : ℕ, ∃ C, ∀ t ∈ I, JetBoundOn k 1 1 (f t) K C

/-- `CxBOn` variant for right-continuous time dependence. This uses the lower limit
line, i.e. ordinary joint continuity on a product including `TimeR`. -/
abbrev CxROn (f : ℝ → E → F) (I : Set ℝ) (S : Set E) : Prop :=
  CxBOn (fun t : TimeR => f t.time) (TimeR.time ⁻¹' I) S

variable {I : Set T} {S : Set E} {f : T → E → F}

lemma CxBOn.bound (hf : CxBOn f I S) {K} (hs : K ⊆ S) (hc : IsCompact K) (i : ℕ) :
    ∃ C, ∀ t ∈ I, ∀ x ∈ K, ‖iteratedFDeriv ℝ i (f t) x‖ ≤ C := by
  obtain ⟨C, h⟩ := hf.jets hs hc i
  exact ⟨_, fun t ht x hx => (h t ht x hx).iter_unit le_rfl⟩

lemma CxBOn.bound₀ (hf : CxBOn f I S) {K} (hs : K ⊆ S) (hc : IsCompact K) :
    ∃ C, ∀ t ∈ I, ∀ x ∈ K, ‖f t x‖ ≤ C := by
  obtain ⟨C, h⟩ := hf.jets hs hc 0
  exact ⟨C, fun t ht x hx => (h t ht x hx).norm_le⟩

lemma CxBOn.mono (hf : CxBOn f I S) {I' : Set T} {S' : Set E} (hi : I' ⊆ I) (hs : S' ⊆ S) :
    CxBOn f I' S' := by
  refine ⟨hf.cx.mono (prod_mono hi hs), ?_⟩
  intro K hK hc k
  obtain ⟨C, h⟩ := hf.jets (hK.trans hs) hc k
  exact ⟨C, fun t ht => h t (hi ht)⟩

lemma SpatialContDiffOn.cxBOn (hf : SpatialContDiffOn ∞ f (I ×ˢ S))
    (hb : ∀ ⦃K⦄, K ⊆ S → IsCompact K → ∀ i, ∃ C, ∀ t ∈ I, ∀ x ∈ K,
      ‖_root_.iteratedFDeriv ℝ i (f t) x‖ ≤ C) :
    CxBOn f I S := by
  refine ⟨hf, ?_⟩
  intro K hs hc k
  choose C hC using hb hs hc
  exact ⟨_, fun t ht x hx => jetAt_of_terms
    ((hf.smooth ⟨ht, hs hx⟩).of_le (nat_le_infty k)) (fun i => jetWeight 1 1 i * C i)
    (fun i _ => mul_le_mul_of_nonneg_left (hC i t ht x hx) (jetWeight_nonneg ..))⟩

lemma SpatialContDiffOn.cxBOn_compact (hf : SpatialContDiffOn ∞ f (I ×ˢ S)) (hI : IsCompact I) :
    CxBOn f I S := by
  apply hf.cxBOn
  intro K hs hc i
  obtain ⟨C, h⟩ := (hI.prod hc).exists_bound_of_continuousOn
    ((hf.cont i (nat_le_infty i)).mono (prod_mono Subset.rfl hs))
  exact ⟨C, fun t ht x hx => h (t, x) ⟨ht, hx⟩⟩

lemma CxBOn.param (hf : CxBOn f I S)
    {T' : Type*} [TopologicalSpace T'] {I' : Set T'} (q : T' → T)
    (hq : ContinuousOn q I') (hm : MapsTo q I' I) :
    CxBOn (fun t => f (q t)) I' S := by
  refine ⟨hf.cx.param q (hq.comp continuousOn_fst fun _ hp => hp.1)
    (fun _ hp => ⟨hm hp.1, hp.2⟩), ?_⟩
  intro K hs hc k
  obtain ⟨C, h⟩ := hf.jets hs hc k
  exact ⟨C, fun _ ht => h _ (hm ht)⟩

lemma cxBOn_param {f : T → F} (hf : ContinuousOn f I) {C : ℝ}
    (hb : ∀ t ∈ I, ‖f t‖ ≤ C) :
    CxBOn (fun t _ => f t) I S :=
  ⟨cxOn_param (hf.comp continuousOn_fst fun _ hp => hp.1),
    fun _ _ _ _ => ⟨C, fun t ht => (JetBoundOn.const (f t)).weaken (hb t ht)⟩⟩

lemma cxBOn_space {f : E → F} (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) :
    CxBOn (fun _ => f) I S := by
  have h : SpatialContDiffOn ∞ (fun _ : Unit => f) (univ ×ˢ S) :=
    cxOn_space fun _ _ hp => hf _ hp.2
  exact (h.cxBOn_compact isCompact_univ).param (fun _ => ()) continuousOn_const
    (mapsTo_univ ..)

lemma cxBOn_id : CxBOn (fun _ x => x) I (S : Set E) :=
  cxBOn_space fun _ _ => contDiffAt_id

lemma CxBOn.prodMk (hf : CxBOn f I S) {g : T → E → G} (hg : CxBOn g I S) :
    CxBOn (fun t x => (f t x, g t x)) I S := by
  refine ⟨hf.cx.prodMk hg.cx, ?_⟩
  intro K hs hc k
  obtain ⟨_, hf'⟩ := hf.jets hs hc k
  obtain ⟨_, hg'⟩ := hg.jets hs hc k
  exact ⟨_, fun t ht => (hf' t ht).prodMk (hg' t ht)⟩

lemma CxBOn.map (hf : CxBOn f I S) (L : F →L[ℝ] G) :
    CxBOn (fun t x => L (f t x)) I S := by
  refine ⟨hf.cx.postcomp L (by fun_prop), ?_⟩
  intro K hs hc k
  obtain ⟨_, h⟩ := hf.jets hs hc k
  exact ⟨_, fun t ht => (h t ht).map L⟩

lemma CxBOn.clm_apply {f : T → E → F →L[ℝ] G} {g : T → E → F}
    (hf : CxBOn f I S) (hg : CxBOn g I S) :
    CxBOn (fun t x => f t x (g t x)) I S := by
  refine ⟨hf.cx.clm_apply hg.cx, ?_⟩
  intro K hs hc k
  obtain ⟨_, hf'⟩ := hf.jets hs hc k
  obtain ⟨_, hg'⟩ := hg.jets hs hc k
  exact ⟨_, fun t ht => (hf' t ht).clm_apply (hg' t ht)⟩

lemma CxBOn.add (hf : CxBOn f I S) {g : T → E → F} (hg : CxBOn g I S) :
    CxBOn (fun t x => f t x + g t x) I S :=
  (hf.prodMk hg).map (ContinuousLinearMap.fst ℝ F F + .snd ℝ F F)

lemma CxBOn.neg (hf : CxBOn f I S) :
    CxBOn (fun t x => -f t x) I S :=
  hf.map (-ContinuousLinearMap.id ℝ F)

lemma CxBOn.sub (hf : CxBOn f I S) {g : T → E → F} (hg : CxBOn g I S) :
    CxBOn (fun t x => f t x - g t x) I S := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma CxBOn.smul {g : T → E → ℝ} (hg : CxBOn g I S) (hf : CxBOn f I S) :
    CxBOn (fun t x => g t x • f t x) I S :=
  (hg.map (ContinuousLinearMap.lsmul ℝ ℝ)).clm_apply hf

lemma CxBOn.fderiv (hf : CxBOn f I S) :
    CxBOn (fun t => fderiv ℝ (f t)) I S := by
  refine ⟨hf.cx.fderiv le_rfl, ?_⟩
  intro K hs hc k
  obtain ⟨_, h⟩ := hf.jets hs hc (k + 1)
  exact ⟨_, fun t ht => (h t ht).fderiv one_pos⟩

lemma CxBOn.iter (hf : CxBOn f I S) (i : ℕ) :
    CxBOn (fun t => iteratedFDeriv ℝ i (f t)) I S := by
  refine ⟨hf.cx.iteratedFDeriv i (show (∞ : ℕ∞ω) + i ≤ ∞ from WithTop.coe_le_coe.mpr le_top), ?_⟩
  intro K hs hc k
  obtain ⟨_, h⟩ := hf.jets hs hc (k + i)
  exact ⟨_, fun t ht => (h t ht).iter one_pos⟩

/-- Composition along a family mapping compacts collectively into compacts. -/
lemma CxBOn.comp {g : T → F → G} {U : Set F}
    (hg : CxBOn g I U) (hf : CxBOn f I S)
    (hm : ∀ ⦃K⦄, K ⊆ S → IsCompact K → ∃ L ⊆ U, IsCompact L ∧ ∀ t ∈ I, MapsTo (f t) K L) :
    CxBOn (fun t x => g t (f t x)) I S := by
  constructor
  · apply hg.cx.comp hf.cx
    intro p hp
    obtain ⟨_, hL, _, h⟩ := hm (singleton_subset_iff.mpr hp.2) isCompact_singleton
    exact ⟨hp.1, hL (h _ hp.1 (mem_singleton _))⟩
  · intro K hs hc k
    obtain ⟨_, hL, hcL, h⟩ := hm hs hc
    obtain ⟨_, hf'⟩ := hf.jets hs hc k
    obtain ⟨_, hg'⟩ := hg.jets hL hcL k
    exact ⟨_, fun t ht => (hg' t ht).comp_unit (hf' t ht) (h t ht)⟩

lemma CxBOn.comp_univ [FiniteDimensional ℝ F] {g : T → F → G}
    (hg : CxBOn g I univ) (hf : CxBOn f I S) :
    CxBOn (fun t x => g t (f t x)) I S := by
  let := FiniteDimensional.proper_real F
  apply hg.comp hf
  intro K hs hc
  obtain ⟨C, h⟩ := hf.bound₀ hs hc
  exact ⟨_, subset_univ _, isCompact_closedBall 0 C,
    fun t ht x hx => by simpa using h t ht x hx⟩

section Right

variable {I : Set ℝ} {f : ℝ → E → F}

lemma CxROn.continuousOnR (hf : CxROn f I S) {x : E} (hx : x ∈ S) :
    ContinuousOnR (fun t => f t x) I := by
  rw [← TimeR.continuousOn_time_iff]
  exact hf.cx.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ ht => ⟨ht, hx⟩)

lemma CxROn.smooth (hf : CxROn f I S) {t : ℝ} (ht : t ∈ I) {x : E} (hx : x ∈ S) :
    ContDiffAt ℝ ∞ (f t) x :=
  hf.cx.smooth (t := ⟨t⟩) ⟨ht, hx⟩

-- A few convenient restatements; for algebra etc. just use the `CxBOn` lemmas.

lemma cxROn_param {f : ℝ → F} (hf : ContinuousOnR f I) {C : ℝ}
    (hb : ∀ t ∈ I, ‖f t‖ ≤ C) :
    CxROn (fun t _ => f t) I S :=
  cxBOn_param hf.comp_time (fun _ ht => hb _ ht)

lemma cxROn_space {f : E → F} (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) :
    CxROn (fun _ => f) I S :=
  cxBOn_space hf

lemma CxROn.mono (hf : CxROn f I S) {I' : Set ℝ} {S' : Set E} (hi : I' ⊆ I) (hs : S' ⊆ S) :
    CxROn f I' S' :=
  CxBOn.mono hf (preimage_mono hi) hs

lemma CxROn.iter (hf : CxROn f I S) (i : ℕ) :
    CxROn (fun t => iteratedFDeriv ℝ i (f t)) I S :=
  CxBOn.iter hf i

lemma CxROn.comp {g : ℝ → F → G} {U : Set F}
    (hg : CxROn g I U) (hf : CxROn f I S)
    (hm : ∀ ⦃K⦄, K ⊆ S → IsCompact K → ∃ L ⊆ U, IsCompact L ∧ ∀ t ∈ I, MapsTo (f t) K L) :
    CxROn (fun t x => g t (f t x)) I S :=
  CxBOn.comp hg hf (fun _ hs hc => by
    obtain ⟨L, hL, hcL, h⟩ := hm hs hc
    exact ⟨L, hL, hcL, fun _ ht => h _ ht⟩)

lemma CxROn.bound (hf : CxROn f I S) {K} (hs : K ⊆ S) (hc : IsCompact K) (i : ℕ) :
    ∃ C, ∀ t ∈ I, ∀ x ∈ K, ‖iteratedFDeriv ℝ i (f t) x‖ ≤ C := by
  obtain ⟨C, h⟩ := CxBOn.bound hf hs hc i
  exact ⟨C, fun t => h ⟨t⟩⟩

end Right
end Bounds

/-! ## FTC on intervals -/

open _root_.MeasureTheory

variable {I : Set ℝ} {s t : ℝ}

private lemma lower {T : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
    {I : Set T} {s t : T} (hs : s ∈ I) (ht : t ∈ I) :
    ∃ a ∈ I, Ici a ∈ 𝓝[I] s ∧ Ici a ∈ 𝓝[I] t := by
  by_cases h : ∃ a ∈ I, a < min s t
  · obtain ⟨a, ha, ha'⟩ := h
    exact ⟨a, ha, nhdsWithin_le_nhds (Ici_mem_nhds (lt_min_iff.mp ha').1),
      nhdsWithin_le_nhds (Ici_mem_nhds (lt_min_iff.mp ha').2)⟩
  push Not at h
  refine ⟨min s t, min_rec' (· ∈ I) hs ht, ?_, ?_⟩ <;>
    exact mem_of_superset self_mem_nhdsWithin (fun x => h x)

lemma exists_Icc_nhdsWithin₂ (hI : I.OrdConnected) (hs : s ∈ I) (ht : t ∈ I) :
    ∃ a b, Icc a b ⊆ I ∧ s ∈ Icc a b ∧ t ∈ Icc a b ∧
      Icc a b ∈ 𝓝[I] s ∧ Icc a b ∈ 𝓝[I] t := by
  obtain ⟨a, ha, has, hat⟩ := lower hs ht
  obtain ⟨b, hb, hbs, hbt⟩ := lower (T := ℝᵒᵈ) (I := I) hs ht
  exact ⟨a, b, hI.out ha hb, mem_of_mem_nhdsWithin hs (inter_mem has hbs),
    mem_of_mem_nhdsWithin ht (inter_mem hat hbt), inter_mem has hbs, inter_mem hat hbt⟩

lemma hasDerivWithinAt_primitive [CompleteSpace E] (hI : I.OrdConnected) {f : ℝ → E}
    (hf : ContinuousOn f I) (hs : s ∈ I) (ht : t ∈ I) :
    HasDerivWithinAt (fun u => ∫ r in s..u, f r) (f t) I t := by
  obtain ⟨a, b, h, -, htb, -, hn⟩ := exists_Icc_nhdsWithin₂ hI hs ht
  have : Fact (t ∈ Icc a b) := ⟨htb⟩
  have hi := (hf.mono (hI.uIcc_subset hs ht)).intervalIntegrable (μ := volume)
  exact (intervalIntegral.integral_hasDerivWithinAt_right hi
    ((hf.mono h).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hf.mono h t htb)).mono_of_mem_nhdsWithin hn

lemma hasDerivR_of_deriv {u u' : ℝ → F} (hu : ∀ t ∈ I, HasDerivWithinAt u (u' t) I t) :
    HasDerivR u u' I :=
  ⟨fun t ht => (hu t ht).continuousWithinAt, fun t ht => (hu t ht).mono inter_subset_left⟩

section FTC
variable [CompleteSpace F]
variable {u u' : ℝ → F}

lemma HasDerivR.eq_add (hu : HasDerivR u u' I) (h : uIcc s t ⊆ I)
    (hi : IntervalIntegrable u' volume s t) :
    u t = u s + ∫ r in s..t, u' r := by
  rcases le_total s t with hst | hst
  · rw [uIcc_of_le hst] at h
    rw [(hu.mono h).integral_eq_sub hst hi]
    abel
  · rw [uIcc_of_ge hst] at h
    rw [intervalIntegral.integral_symm, (hu.mono h).integral_eq_sub hst hi.symm]
    abel

lemma hasDerivR_of_eq_add (hI : I.OrdConnected) (hu' : ContinuousOnR u' I)
    (hi : ∀ ⦃s t⦄, s ∈ I → t ∈ I → IntervalIntegrable u' volume s t)
    (he : ∀ ⦃s t⦄, s ∈ I → t ∈ I → u t = u s + ∫ r in s..t, u' r) :
    HasDerivR u u' I := by
  have h {a b : ℝ} (h : Icc a b ⊆ I) (hab : a ≤ b) : HasDerivR u u' (Icc a b) := by
    have ha := h (left_mem_Icc.mpr hab)
    have hp := (hu'.mono h).hasDerivR_integral (hi ha (h (right_mem_Icc.mpr hab)))
    exact ((HasDerivR.const (u a) _).add hp).congr
      (fun _ hr => he ha (h hr)) (fun _ _ => (zero_add _).symm)
  constructor <;> intro t ht <;>
    obtain ⟨a, b, hK, ht', -, hn, -⟩ := exists_Icc_nhdsWithin₂ hI ht ht
  · exact ((h hK (ht'.1.trans ht'.2)).cont t ht').mono_of_mem_nhdsWithin hn
  · apply ((h hK (ht'.1.trans ht'.2)).deriv t ht').mono_of_mem_nhdsWithin
    exact inter_mem (nhdsWithin_mono _ inter_subset_left hn)
      (mem_of_superset self_mem_nhdsWithin inter_subset_right)

lemma HasDerivR.deriv_of_continuous (hu : HasDerivR u u' I) (hI : I.OrdConnected)
    (hc : ContinuousOn u' I) (ht : t ∈ I) :
    HasDerivWithinAt u (u' t) I t :=
  ((hasDerivWithinAt_primitive hI hc ht ht).const_add (u t)).congr_of_mem
    (fun _ hs => HasDerivR.eq_add hu (hI.uIcc_subset ht hs)
      (hc.mono (hI.uIcc_subset ht hs)).intervalIntegrable) ht

end FTC

variable {S : Set E} {f g : ℝ → E → F} {x : E} {k : ℕ∞ω}

/-! ## Interchanging space and time -/

/-- Sufficient regularity for the interchange. Tame spatial regularity a.e.,
with right continuity for each spatial derivative;
follows both from `SpatialContDiffOn` (at most C^∞) and `CxROn` (finite-dimensional space). -/
structure CxTime (k : ℕ∞ω) (g : ℝ → E → F) (I : Set ℝ) (S : Set E) : Prop where
  ord : I.OrdConnected
  isOpen : IsOpen S
  int : ∀ ⦃s t⦄, s ∈ I → t ∈ I → SmoothIntegrand k g (volume.restrict (uIoc s t)) S
  cont : ∀ x ∈ S, ∀ i : ℕ, i ≤ k →
    ContinuousOnR (fun t => iteratedFDeriv ℝ i (g t) x) I

lemma SpatialContDiffOn.cxTime (hg : SpatialContDiffOn k g (I ×ˢ S))
    (hk : k ≤ ∞) (hI : I.OrdConnected)
    (hS : IsOpen S) :
    CxTime k g I S :=
  ⟨hI, hS, fun _ _ hs ht =>
    (hg.mono (prod_mono (hI.uIcc_subset hs ht) Subset.rfl)).smoothIntegrand_interval hk hS,
    fun _ hx _ hi => continuousOnR_of_continuousOn
      ((hg.cont _ hi).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ ht => ⟨ht, hx⟩))⟩

lemma CxROn.cxTime [FiniteDimensional ℝ E] (hg : CxROn g I S)
    (hI : I.OrdConnected) (hS : IsOpen S) :
    CxTime ∞ g I S := by
  let := FiniteDimensional.proper_real E
  refine ⟨hI, hS, ?_, fun _ hx i _ => (hg.iter i).continuousOnR hx⟩
  intro s t hs ht
  have hi := uIoc_subset_uIcc.trans (hI.uIcc_subset hs ht)
  have ae : ∀ᵐ r ∂volume.restrict (uIoc s t), r ∈ I :=
    (ae_restrict_mem measurableSet_Ioc).mono hi
  refine ⟨le_rfl, hS, ae.mono (fun _ hr _ hx => hg.smooth hr hx), fun i _ => ?_⟩
  refine ⟨fun x hx => (((hg.iter i).continuousOnR hx).mono hi).aestronglyMeasurable
    measurableSet_Ioc, ?_⟩
  intro x hx
  obtain ⟨K, hc, hn, hK⟩ := exists_compact_subset hS hx
  obtain ⟨_, hb⟩ := hg.bound hK hc i
  exact ⟨K, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hn), _, intervalIntegrable_iff.mp
    intervalIntegrable_const, ae.mono hb⟩

lemma CxTime.primitive (hg : CxTime k g I S) (hs : s ∈ I) :
    SpatialContDiffOn k (fun t x => ∫ r in s..t, g r x) (I ×ˢ S) := by
  apply cxOn_of_nhds
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  obtain ⟨a, b, h, hs', -, -, hn⟩ := exists_Icc_nhdsWithin₂ hg.ord hs ht
  rw [← uIcc_of_le (hs'.1.trans hs'.2)] at h hn hs'
  refine ⟨_, ?_, (hg.int (h left_mem_uIcc) (h right_mem_uIcc)).cxOn_primitive hs'⟩
  rw [nhdsWithin_prod_eq]
  exact prod_mem_prod hn self_mem_nhdsWithin

variable [CompleteSpace F]

namespace CxTime

/-- If `g` supplies the right derivative of `f`, each spatial derivative of `g`
supplies the right derivative of the corresponding spatial derivative of `f`. -/
theorem deriv_iter (hg : CxTime k g I S) (hf : SpatialContDiffOn k f (I ×ˢ S))
    (hd : ∀ x ∈ S, HasDerivR (fun t => f t x) (fun t => g t x) I)
    (hx : x ∈ S) {i : ℕ} (hi : i ≤ k) :
    HasDerivR (fun t => iteratedFDeriv ℝ i (f t) x)
      (fun t => iteratedFDeriv ℝ i (g t) x) I := by
  apply hasDerivR_of_eq_add hg.ord (hg.cont x hx i hi)
    (fun _ _ hs ht => intervalIntegrable_iff.mpr ((hg.int hs ht).iter_integrable hx hi))
  intro s t hs ht
  have he : f t =ᶠ[𝓝 x] f s + fun y => ∫ r in s..t, g r y :=
    mem_of_superset (hg.isOpen.mem_nhds hx) fun y hy =>
      HasDerivR.eq_add (hd y hy) (hg.ord.uIcc_subset hs ht)
        (intervalIntegrable_iff.mpr ((hg.int hs ht).integrable hy))
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_add_apply
    ((hf.smooth ⟨hs, hx⟩).of_le hi) (((hg.int hs ht).contDiffAt_interval hx).of_le hi),
    (hg.int hs ht).iter_interval hx hi]

theorem deriv_fderiv (hg : CxTime k g I S) (hf : SpatialContDiffOn k f (I ×ˢ S))
    (hd : ∀ x ∈ S, HasDerivR (fun t => f t x) (fun t => g t x) I)
    (hx : x ∈ S) (hk : 1 ≤ k) :
    HasDerivR (fun t => fderiv ℝ (f t) x) (fun t => fderiv ℝ (g t) x) I := by
  have h := (hg.deriv_iter hf hd hx (i := 1) (by simpa)).map
    (continuousMultilinearCurryFin1 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
  apply h.congr <;> intro t _ <;> ext <;> simp

end CxTime

theorem time_deriv_iter (hf : SpatialContDiffOn k f (I ×ˢ S)) (hg : SpatialContDiffOn k g (I ×ˢ S))
    (hk : k ≤ ∞) (hI : I.OrdConnected) (hS : IsOpen S)
    (hd : ∀ x ∈ S, ∀ t ∈ I, HasDerivWithinAt (fun t => f t x) (g t x) I t)
    (hx : x ∈ S) (ht : t ∈ I) {i : ℕ} (hi : i ≤ k) :
    HasDerivWithinAt (fun t => iteratedFDeriv ℝ i (f t) x) (iteratedFDeriv ℝ i (g t) x) I t :=
  HasDerivR.deriv_of_continuous
    ((hg.cxTime hk hI hS).deriv_iter hf (fun _ hy => hasDerivR_of_deriv (hd _ hy))
    hx hi) hI
    ((hg.cont i hi).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ h => ⟨h, hx⟩)) ht

theorem time_deriv_fderiv (hf : SpatialContDiffOn k f (I ×ˢ S)) (hg : SpatialContDiffOn k g (I ×ˢ S))
    (hk : 1 ≤ k) (hI : I.OrdConnected) (hS : IsOpen S)
    (hd : ∀ x ∈ S, ∀ t ∈ I, HasDerivWithinAt (fun t => f t x) (g t x) I t)
    (hx : x ∈ S) (ht : t ∈ I) :
    HasDerivWithinAt (fun t => fderiv ℝ (f t) x) (fderiv ℝ (g t) x) I t :=
  HasDerivR.deriv_of_continuous (((hg.of_le hk).cxTime (by simp) hI hS).deriv_fderiv (hf.of_le hk)
    (fun _ hy => hasDerivR_of_deriv (hd _ hy)) hx le_rfl) hI
    ((hg.continuousOn_fderiv hk).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ h => ⟨h, hx⟩)) ht

omit [CompleteSpace F] in
lemma contDiffOn_of_partials (hf : SpatialContDiffOn 1 f (I ×ˢ S)) (hS : IsOpen S)
    (hd : ∀ x ∈ S, ∀ t ∈ I, HasDerivWithinAt (fun t => f t x) (g t x) I t)
    {n : ℕ} (hg : ContDiffOn ℝ n (Function.uncurry g) (I ×ˢ S))
    (hx : ContDiffOn ℝ n (fun p => fderiv ℝ (f p.1) p.2) (I ×ˢ S)) :
    ContDiffOn ℝ (n + 1) (Function.uncurry f) (I ×ˢ S) := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)
  exact hf.contDiffOn_uncurry hS (f' := fun t x => L (g t x))
    (fun _ _ hp => (hd _ hp.2 _ hp.1).hasFDerivWithinAt)
    (L.contDiff.comp_contDiffOn hg) hx

end

universe u v
variable {E : Type u} {F : Type (max u v)}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f g : ℝ → E → F} {I : Set ℝ} {S : Set E}

/-- Joint regularity from spatial regularity and a time derivative. -/
theorem SpatialContDiffOn.joint_succ {n : ℕ} (hf : SpatialContDiffOn (n + 1) f (I ×ˢ S))
    (hI : I.OrdConnected) (hS : IsOpen S)
    (hd : ∀ x ∈ S, ∀ t ∈ I, HasDerivWithinAt (fun t => f t x) (g t x) I t)
    (hg : ContDiffOn ℝ n (Function.uncurry g) (I ×ˢ S)) :
    ContDiffOn ℝ (n + 1) (Function.uncurry f) (I ×ˢ S) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, zero_add] at hf ⊢
    exact contDiffOn_of_partials hf hS hd hg
      (by simpa using hf.continuousOn_fderiv le_rfl)
  | succ n ih =>
    refine contDiffOn_of_partials (hf.of_le le_add_self) hS hd hg ?_
    rw [Nat.cast_succ] at hf hg ⊢
    exact ih (hf.fderiv le_rfl)
      (fun _ hx _ ht => time_deriv_fderiv (hf.of_le le_self_add)
        (cxOn_of_contDiffOn hg hS) le_add_self hI hS hd hx ht)
      (contDiffOn_partial hg hS le_rfl)

end JointSpatial

end

end OAI.Analysis.Calculus
