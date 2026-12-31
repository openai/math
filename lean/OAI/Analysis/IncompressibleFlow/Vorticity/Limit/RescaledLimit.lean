module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
public import OAI.Analysis.IncompressibleFlow.Vorticity.Compactness
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

noncomputable section

namespace Vorticity.Limit

open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FastVector
open scoped FastVorticity

/-! ## Sampling filter -/

section
open scoped ENNReal

variable {I : Set ℝ}

namespace Lusin

/-- A requirement achievable by throwing out arbitrarily small open sets;
we require it to work also on smaller domains. -/
def Free (I : Set ℝ) (p : Set ℝ → Prop) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ →
    ∃ U, IsOpen U ∧ volume.restrict I U < δ ∧ ∀ K ⊆ I \ U, p K

variable {p q : Set ℝ → Prop}

lemma free_all {ι : Type*} [Countable ι] {r : ι → Set ℝ → Prop}
    (h : ∀ i, Free I (r i)) : Free I (fun K => ∀ i, r i K) := by
  intro δ hδ
  obtain ⟨ε, he, ht⟩ := ENNReal.exists_pos_sum_of_countable' hδ.ne' ι
  choose U ho hμ hK using fun i => h i _ (he i)
  refine ⟨⋃ i, U i, isOpen_iUnion ho, ?_, ?_⟩
  · exact (measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum fun i => (hμ i).le).trans_lt ht)
  · exact fun K hk i => hK i K (hk.trans (sdiff_subset_sdiff_right (subset_iUnion _ i)))

lemma Free.mono (hp : Free I p) (h : ∀ K, p K → q K) : Free I q := by
  intro δ hδ
  obtain ⟨U, ho, hm, hg⟩ := hp δ hδ
  exact ⟨U, ho, hm, fun K hk => h K (hg K hk)⟩

lemma Free.and (hp : Free I p) (hq : Free I q) : Free I (fun K => p K ∧ q K) := by
  let r : Bool → Set ℝ → Prop | false => p | true => q
  exact (free_all (r := r) (by rintro (_|_); exact hp; exact hq)).mono
    (fun _ h => ⟨h false, h true⟩)

lemma free_true : Free I (fun _ => True) :=
  fun _ hδ => ⟨∅, isOpen_empty, by simpa, fun _ _ => trivial⟩

lemma free_ae {r : ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict I, r t) :
    Free I (fun K => ∀ t ∈ K, r t) := by
  intro δ hδ
  obtain ⟨U, hu, ho, hm⟩ := Set.exists_isOpen_lt_of_lt _ _ ((ae_iff.mp h).trans_lt hδ)
  exact ⟨U, ho, hm, fun K hk t ht => by_contra fun hn => (hk ht).2 (hu hn)⟩

lemma free_open (hI : IsCompact I) {s : Set ℝ} (hs : NullMeasurableSet s (volume.restrict I)) :
    Free I (fun K => ∀ t ∈ K, t ∈ s → s ∈ 𝓝[K] t) := by
  have : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using hI.measure_lt_top (μ := volume)⟩
  intro δ hδ
  obtain ⟨O, ho, -, hm⟩ := hs.exists_isOpen_symmDiff_lt (measure_ne_top _ _) hδ.ne'
  obtain ⟨U, hu, hou, hm⟩ := Set.exists_isOpen_lt_of_lt _ _ hm
  refine ⟨U, hou, hm, fun K hk t ht hs => ?_⟩
  have htO : t ∈ O := by_contra fun hn => (hk ht).2 (hu (.inr ⟨hs, hn⟩))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds htO)]
    with x hx hxo using by_contra fun hs => (hk hx).2 (hu (.inl ⟨hxo, hs⟩))

variable {X : Type*} [PseudoMetricSpace X]

lemma free_continuous (hI : IsCompact I) {f : ℝ → X}
    (h : AEStronglyMeasurable f (volume.restrict I)) : Free I (ContinuousOn f) := by
  borelize X
  obtain ⟨s, ⟨E, hE, hs⟩, hmem⟩ := h.isSeparable_ae_range
  have : Countable E := hE
  have hb (i : E) (r : ℚ) :
      NullMeasurableSet (f ⁻¹' Metric.ball i.val r) (volume.restrict I) :=
    h.aemeasurable.nullMeasurable measurableSet_ball
  apply ((free_ae hmem).and
    (free_all fun i => free_all fun r => free_open hI (hb i r))).mono
  rintro K ⟨hrange, hb⟩ t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, he⟩ := exists_rat_btwn (half_pos hε)
  obtain ⟨x, hx, htx⟩ := Metric.mem_closure_iff.mp (hs (hrange t ht)) r hr
  filter_upwards [hb ⟨x, hx⟩ r t ht htx] with y hy
  exact (dist_triangle_right _ _ x).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hy) htx).trans (by linarith only [he]))

/-- Generate a filter: samples are `I \ U`, plus an arbitrary
finite set. One can demand any free condition on `I \ U`, any
threshold on volume and that any finite set of points be included. -/
def basis (I : Set ℝ) : Filter (Set ℝ) where
  sets := {A | ∃ p, Free I p ∧ ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ U, IsOpen U → volume.restrict I U < δ → p (I \ U) →
      ∀ᶠ G : Finset ℝ in atTop, (I \ U) ∪ (G ∩ I : Set ℝ) ∈ A}
  univ_sets := ⟨_, free_true, 1, zero_lt_one, fun _ _ _ _ => .of_forall fun _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨p, hp, δ, hd, h⟩ hsub
    exact ⟨p, hp, δ, hd, fun _ o m u => (h _ o m u).mono fun _ hg => hsub hg⟩
  inter_sets := by
    rintro _ _ ⟨p, hp, δ, hd, h⟩ ⟨q, hq, ε, he, h'⟩
    refine ⟨_, hp.and hq, _, lt_min hd he, ?_⟩
    rintro U ho hm ⟨hpu, hqu⟩
    rw [lt_min_iff] at hm
    exact (h U ho hm.1 hpu).and (h' U ho hm.2 hqu)

instance : (basis I).NeBot := by
  rw [neBot_iff, Ne, ←empty_mem_iff_bot]
  rintro ⟨p, hp, δ, hd, h⟩
  obtain ⟨U, ho, hm, hp⟩ := hp δ hd
  exact (h U ho hm (hp _ Subset.rfl)).exists.choose_spec

end Lusin

/-- The sampling ultrafilter. -/
public def sampler (I : Set ℝ) := Ultrafilter.of (Lusin.basis I)

@[expose] public section

abbrev samples (I : Set ℝ) := (sampler I).toFilter

lemma always_in {t : ℝ} (ht : t ∈ I) : ∀ᶠ K in samples I, t ∈ K :=
  Ultrafilter.of_le (Lusin.basis I) ⟨_, Lusin.free_true, 1, zero_lt_one,
    fun _ _ _ _ => (eventually_ge_atTop ({t} : Finset ℝ)).mono fun _ h =>
      .inr ⟨h (Finset.mem_singleton_self t), ht⟩⟩

lemma sample_compact (hI : IsCompact I) : ∀ᶠ K in samples I, IsCompact K ∧ K ⊆ I :=
  Ultrafilter.of_le (Lusin.basis I) ⟨_, Lusin.free_true, 1, zero_lt_one,
    fun _ ho _ _ => .of_forall fun G =>
      ⟨(hI.diff ho).union (G.finite_toSet.inter_of_left I).isCompact,
        union_subset sdiff_subset inter_subset_right⟩⟩

lemma sample_loss (δ : ℝ≥0∞) (hd : 0 < δ) :
    ∀ᶠ K in samples I, volume (I \ K) < δ := by
  apply Ultrafilter.of_le (Lusin.basis I)
  refine ⟨_, Lusin.free_true, δ, hd, fun U ho hm _ => .of_forall fun G => ?_⟩
  rw [Measure.restrict_apply ho.measurableSet] at hm
  exact lt_of_le_of_lt (measure_mono (show I \ (I \ U ∪ (G ∩ I : Set ℝ)) ⊆ U ∩ I from fun _ hx =>
    ⟨by_contra fun h => hx.2 (.inl ⟨hx.1, h⟩), hx.1⟩)) hm

lemma sample_continuous_all (hI : IsCompact I) {ι : Type*} [Countable ι]
    {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] {f : ∀ i, ℝ → X i}
    (h : ∀ i, AEStronglyMeasurable (f i) (volume.restrict I)) :
    ∀ᶠ K in samples I, ∀ i, ContinuousOn (f i) K :=
  Ultrafilter.of_le (Lusin.basis I) ⟨_,
    Lusin.free_all (fun i => Lusin.free_continuous hI (h i)), 1, zero_lt_one,
    fun _ ho _ hk => .of_forall fun G i =>
      let hg := G.finite_toSet.inter_of_left I
      (hk i).union_of_isClosed (hg.continuousOn _) (hI.diff ho).isClosed hg.isClosed⟩

lemma sample_continuous (hI : IsCompact I) {X : Type*} [PseudoMetricSpace X] {f : ℝ → X}
    (h : AEStronglyMeasurable f (volume.restrict I)) :
    ∀ᶠ K in samples I, ContinuousOn f K :=
  (sample_continuous_all hI (fun _ : Unit => h)).mono fun _ hk => hk ()

/-! ## Holding -/

variable {K : Set ℝ} {t a b : ℝ}

/-- Left-endpoint holding time. -/
def peg (K : Set ℝ) (t : ℝ) : ℝ := sSup (K ∩ Iic t)

lemma peg_eq (ht : t ∈ K) : peg K t = t :=
  (show IsGreatest (K ∩ Iic t) t from ⟨⟨ht, self_mem_Iic⟩, fun _ hs => hs.2⟩).csSup_eq

lemma always_peg (ht : t ∈ I) : ∀ᶠ K in samples I, peg K t = t :=
  (always_in ht).mono fun _ => peg_eq

structure SampleOf (a b : ℝ) (K : Set ℝ) : Prop where
  compact : IsCompact K
  sub : K ⊆ Icc a b
  start : a ∈ K

lemma sample_of (hab : a ≤ b) : ∀ᶠ K in samples (Icc a b), SampleOf a b K := by
  filter_upwards [sample_compact isCompact_Icc, always_in (left_mem_Icc.mpr hab)] with
    K hk ha using ⟨hk.1, hk.2, ha⟩

namespace SampleOf

variable (h : SampleOf a b K)
include h

lemma greatest (ht : t ∈ Icc a b) : IsGreatest (K ∩ Iic t) (peg K t) :=
  (h.compact.inter_right isClosed_Iic).isGreatest_sSup ⟨a, h.start, ht.1⟩

lemma mem (ht : t ∈ Icc a b) : peg K t ∈ K := (h.greatest ht).1.1

lemma time : MapsTo (peg K) (Icc a b) (Icc a b) :=
  fun _ ht => h.sub (h.mem ht)

lemma le (ht : t ∈ Icc a b) : peg K t ≤ t := (h.greatest ht).1.2

lemma right : ContinuousOnR (peg K) (Icc a b) := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro x hx
    filter_upwards [self_mem_nhdsWithin] with s hs using hx.trans_le
      ((h.greatest hs.1).2 ⟨h.mem ht, (h.le ht).trans hs.2⟩)
  · intro x hx
    by_cases hm : t ∈ K
    · rw [peg_eq hm] at hx
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)]
        with s hs hsx using (h.le hs.1).trans_lt hsx
    · obtain ⟨l, r, htr, hg⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        (h.compact.isClosed.isOpen_compl.mem_nhds hm)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htr.2)]
        with s hs hsr
      refine lt_of_le_of_lt ((h.greatest ht).2 ⟨h.mem hs.1, ?_⟩) hx
      exact le_of_not_gt (fun hgt => hg ⟨htr.1.trans hgt, (h.le hs.1).trans_lt hsr⟩ (h.mem hs.1))

lemma dist_le_loss (ht : t ∈ Icc a b) :
    dist (peg K t) t ≤ volume.real (Icc a b \ K) := by
  have hsub : Ioc (peg K t) t ⊆ Icc a b \ K := fun x hx =>
    ⟨⟨(h.time ht).1.trans hx.1.le, hx.2.trans ht.2⟩,
      fun hm => hx.1.not_ge ((h.greatest ht).2 ⟨hm, hx.2⟩)⟩
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h.le ht)),
    ← Real.volume_real_Ioc_of_le (h.le ht)]
  exact measureReal_mono hsub ((measure_mono sdiff_subset).trans_lt
    isCompact_Icc.measure_lt_top).ne

end SampleOf

lemma sample_loss_real (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ K in samples I, volume.real (I \ K) < δ :=
  (sample_loss _ (ENNReal.ofReal_pos.mpr hd)).mono fun _ hx =>
    (ENNReal.toReal_lt_toReal (ne_top_of_lt hx) ENNReal.ofReal_ne_top |>.mpr hx).trans_eq
      (ENNReal.toReal_ofReal hd.le)

lemma sample_peg_near (hab : a ≤ b) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ K in samples (Icc a b), ∀ t ∈ Icc a b, dist (peg K t) t < δ := by
  filter_upwards [sample_of hab, sample_loss_real δ hd] with
    K hk hδ t ht using (hk.dist_le_loss ht).trans_lt hδ

/-! ## Right-continuous approximation -/

variable {E : Type*} [NormedAddCommGroup E]

lemma SampleOf.brcOn (hk : SampleOf a b K) {f : ℝ → E} (hf : ContinuousOn f K) :
    BRCOn (f ∘ peg K) (Icc a b) := by
  refine ⟨fun t ht => (hf _ (hk.mem ht)).comp (hk.right _ ht) (fun _ hs => hk.mem hs.1), ?_⟩
  obtain ⟨M, hM⟩ := hk.compact.exists_bound_of_continuousOn hf
  exact ⟨M, fun _ ht => hM _ (hk.mem ht)⟩

lemma sample_brcOn (hab : a ≤ b) {f : ℝ → E} (hf : HistOn f (Icc a b)) :
    ∀ᶠ K in samples (Icc a b), BRCOn (f ∘ peg K) (Icc a b) := by
  filter_upwards [sample_of hab, sample_continuous isCompact_Icc hf.meas]
    with K hk hc using hk.brcOn hc

variable [NormedSpace ℝ E]
variable {L : ℝ} {k d : ℕ} {f : ℝ → V d → E}

lemma SampleOf.cxRPer (hk : SampleOf a b K) (hL : 0 < L) (hf : MeasPer k L f (Icc a b))
    (hc : ContinuousOn (fun t => toBUC k (f t)) K) :
    CxRPer k L (f ∘ peg K) (Icc a b) :=
  (CxRPer.of_buc (hk.brcOn hc) (fun t ht => show IsPer L ⇑(toBUC k (f (peg K t))) from
    (hf.coe_toBUC hL _ (hk.time ht)).symm ▸ hf.per _ (hk.time ht))).congr
    (fun _ ht => (hf.coe_toBUC hL _ (hk.time ht)).symm)

variable [SecondCountableTopology E] [CompleteSpace E]

lemma sample_cxRPer (hab : a ≤ b) (hL : 0 < L) (hf : MeasPer k L f (Icc a b)) :
    ∀ᶠ K in samples (Icc a b), CxRPer k L (f ∘ peg K) (Icc a b) := by
  filter_upwards [sample_of hab, sample_continuous isCompact_Icc
      (hf.histOn_toBUC hL measurableSet_Icc).meas] with K hk hc
  exact hk.cxRPer hL hf hc

lemma sample_cxRPer_infty (hab : a ≤ b) (hL : 0 < L) (hf : ∀ k, MeasPer k L f (Icc a b)) :
    ∀ᶠ K in samples (Icc a b), CxRPer ∞ L (f ∘ peg K) (Icc a b) := by
  filter_upwards [sample_of hab, sample_continuous_all isCompact_Icc
      (fun k => ((hf k).histOn_toBUC hL measurableSet_Icc).meas)] with K hk hc
  exact cxRPer_infty_iff.mpr fun k => hk.cxRPer hL (hf k) (hc k)

end
end

@[expose] public section

/-! ## Convergence in BUC of unbundled functions -/

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I Ω : Set ℝ} {L : ℝ}

section

variable {ι : Type*}

/-- Eventual BUC and convergence through order k. -/
def ToBC (k : ℕ) (l : Filter ι) (f : ι → V d → E) (u : V d → E) : Prop :=
  ∃ (w : ι → BUC k (V d) E) (v : BUC k (V d) E),
    Tendsto w l (𝓝 v) ∧ (∀ᶠ i in l, ⇑(w i) = f i) ∧ ⇑v = u

namespace ToBC

variable {k : ℕ} {l : Filter ι} {f g : ι → V d → E} {u v : V d → E}

lemma mono (h : ToBC k l f u) {l'} (hl : l' ≤ l) : ToBC k l' f u :=
  let ⟨w, z, ht, he, hz⟩ := h
  ⟨w, z, ht.mono_left hl, he.filter_mono hl, hz⟩

lemma of_eq (hL : 0 < L) (h : SpatiallyPeriodic k L u) (he : ∀ᶠ i in l, f i = u) : ToBC k l f u :=
  ⟨fun _ => h.buc hL, _, tendsto_const_nhds, he.mono fun _ => Eq.symm, rfl⟩

lemma const (hL : 0 < L) (h : SpatiallyPeriodic k L u) :
    ToBC k l (fun _ => u) u :=
  of_eq hL h (.of_forall fun _ => rfl)

lemma zero : ToBC k l (fun _ => 0) (0 : V d → E) :=
  ⟨fun _ => 0, _, tendsto_const_nhds, .of_forall fun _ => rfl, rfl⟩

lemma apply (h : ToBC k l f u) (x : V d) :
    Tendsto (fun i => f i x) l (𝓝 (u x)) := by
  obtain ⟨w, z, ht, he, rfl⟩ := h
  exact ((BUC.evalCLM ℝ x).continuous.continuousAt.tendsto.comp ht).congr'
    (he.mono fun _ h => congrFun h x)

lemma of_le (h : ToBC k l f u) {j} (hj : j ≤ k) : ToBC j l f u :=
  let ⟨_, _, ht, he, hz⟩ := h
  ⟨_, _, (BUC.orderCLM ℝ hj).continuous.continuousAt.tendsto.comp ht, he, hz⟩

lemma cost (h : ToBC k l f u) :
    Tendsto (fun i => bcNorm k (f i)) l (𝓝 (bcNorm k u)) := by
  obtain ⟨w, z, ht, he, rfl⟩ := h
  exact ht.norm.congr' (he.mono fun _ h => congrArg (bcNorm k) h)

lemma add (hf : ToBC k l f u) (hg : ToBC k l g v) :
    ToBC k l (fun i => f i + g i) (u + v) := by
  obtain ⟨_, _, ht, he, rfl⟩ := hf
  obtain ⟨_, _, ht', he', rfl⟩ := hg
  exact ⟨_, _, ht.add ht',
    (he.and he').mono (fun _ h => congrArg₂ (· + ·) h.1 h.2), rfl⟩

lemma smul (hf : ToBC k l f u) {a : ι → ℝ} {b : ℝ} (ha : Tendsto a l (𝓝 b)) :
    ToBC k l (fun i => a i • f i) (b • u) := by
  obtain ⟨_, _, ht, he, rfl⟩ := hf
  exact ⟨_, _, ha.smul ht, he.mono (fun i h => congrArg (a i • ·) h), rfl⟩

lemma sub (hf : ToBC k l f u) (hg : ToBC k l g v) :
    ToBC k l (fun i => f i - g i) (u - v) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using
    hf.add (hg.smul (tendsto_const_nhds (x := (-1:ℝ))))

variable {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma lin (hf : ToBC k l f u) {D : (V d → E) → V d → F} {n : ℕ}
    (hd : BUCLin ℝ n D) {j} (hj : j + n ≤ k) :
    ToBC j l (fun i => D (f i)) (D u) := by
  obtain ⟨_, _, ht, he, rfl⟩ := hf.of_le hj
  exact ⟨_, _, (hd.lift j).continuous.continuousAt.tendsto.comp ht,
    he.mono (fun _ h => congrArg D h), rfl⟩

lemma bil (hf : ToBC k l f u) {k'} {g : ι → V d → F} {v} (hg : ToBC k' l g v)
    {B : (V d → E) → (V d → F) → V d → G} {n m : ℕ} (hb : BUCBil ℝ n m B)
    {j} (hn : j + n ≤ k) (hm : j + m ≤ k') :
    ToBC j l (fun i => B (f i) (g i)) (B u v) := by
  obtain ⟨_, _, ht, he, rfl⟩ := hf.of_le hn
  obtain ⟨_, _, ht', he', rfl⟩ := hg.of_le hm
  exact ⟨_, _, (hb.lift j).isBoundedBilinearMap.continuous.continuousAt.tendsto.comp
    (ht.prodMk_nhds ht'),
    (he.and he').mono (fun _ h => congrArg₂ B h.1 h.2), rfl⟩

lemma biotSavart [KernelTheory] {f : ι → R3 → R3} {u} (hf : ToBC k l f u) (hL : 0 < L) :
    ToBC k l (fun i => biotSavart L (f i)) (biotSavart L u) :=
  hf.lin (.biotSavart hL) le_rfl

lemma uniform (hf : ToBC k l f u) : TendstoUniformly f u l := by
  obtain ⟨w, z, ht, he, rfl⟩ := hf
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [he, Metric.tendsto_nhds.mp ht _ hε] with i hi hb x
  rw [← hi, dist_comm]
  exact lt_of_le_of_lt ((w i).dist_apply_le z x) hb

lemma of_uniform (hL : 0 < L) (hu : SpatiallyPeriodic 0 L u)
    (hf : ∀ᶠ i in l, SpatiallyPeriodic 0 L (f i)) (ht : TendstoUniformly f u l) :
    ToBC 0 l f u := by
  have he : ∀ᶠ i in l, ⇑(toBUC 0 (f i)) = f i :=
    hf.mono fun _ h => h.coe_toBUC hL
  refine ⟨_, hu.buc hL, ?_, he, rfl⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he, Metric.tendstoUniformly_iff.mp ht _ (half_pos hε)] with i hi ht
  rw [dist_comm]
  refine lt_of_le_of_lt (BUC.dist_le_iff.mpr ?_) (half_lt_self hε)
  intro x
  rw [djet_zero_order, hi]
  exact (ht x).le

lemma box (hf : ToBC k l f u) (hL : 0 < L) :
    Tendsto (fun i => ∫ x in perBox L, f i x) l (𝓝 (∫ x in perBox L, u x)) := by
  simp_rw [integral_perBox_eq hL]
  apply Tendsto.const_smul
  obtain ⟨_, _, ht, he, rfl⟩ := hf
  exact (((BUC.perAvgCLM ℝ hL).continuous.tendsto _).comp ht).congr'
    (he.mono fun _ h => congrArg (perAvg L) h)

end ToBC

end

/-! ## Recording simultaneous limits -/

/-- A countably generated collection of conditions on samples that are
all true eventually (individually). This gives a convenient way to
extract **sequences** when passing to limits in integral identities. -/
structure Record (I : Set ℝ) where
  basis : Filter (Set ℝ)
  countable : basis.IsCountablyGenerated
  sub : samples I ≤ basis

namespace Record

attribute [instance] countable

/-- Find a record containing three requested records. -/
lemma join (a b c : Record I) :
    ∃ p : Record I, p.basis ≤ a.basis ∧ p.basis ≤ b.basis ∧ p.basis ≤ c.basis :=
  ⟨⟨a.basis ⊓ (b.basis ⊓ c.basis), inferInstance, le_inf a.sub (le_inf b.sub c.sub)⟩,
   inf_le_left, inf_le_right.trans inf_le_left, inf_le_right.trans inf_le_right⟩

/-- Observing convergence at time t on the samples containing t. -/
def visit (p : Record I) (t : ℝ) := p.basis ⊓ 𝓟 {K | t ∈ K}

lemma samples_visit (p : Record I) {t} (ht : t ∈ I) : samples I ≤ p.visit t :=
  le_inf p.sub (le_principal_iff.mpr (always_in ht))

lemma visit_le (p : Record I) (t) : p.visit t ≤ p.basis := inf_le_left

lemma mem (p : Record I) (t) : ∀ᶠ K in p.visit t, t ∈ K :=
  le_principal_iff.mp (show p.visit t ≤ 𝓟 {K | t ∈ K} from inf_le_right)

lemma peg (p : Record I) (t) : ∀ᶠ K in p.visit t, peg K t = t :=
  (p.mem t).mono fun _ => peg_eq

end Record

/-! ## Compact paths -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {k : ℕ} {B M : ℝ}

/-- Canonical pointwise candidate. -/
def still {Y : Type*} [TopologicalSpace Y] [Nonempty Y] {α : Type*}
    (I : Set ℝ) (f : Set ℝ → ℝ → α → Y) (t : ℝ) (x : α) :=
  limUnder (samples I) (f · t x)

lemma still_path [ProperSpace X] (hL : 0 < L) {u : Set ℝ → ℝ → V d → X}
    {a b : ℝ} (hu : ∀ᶠ K in samples Ω, PathBound k L (Icc a b) B M (u K)) :
    CxPer k L (still Ω u) (Icc a b) ∧
    ∃ p : Record Ω, ∀ t ∈ Icc a b, ToBC k p.basis (u · t) (still Ω u t) := by
  obtain ⟨D, hD, hper, hmem⟩ := compact_paths (E := X) (d := d) k hL a b B M
  let S := {K | PathBound k L (Icc a b) B M (u K)}
  choose! F hF he using fun K (h : K ∈ S) => hmem _ h
  obtain ⟨g, hg, ht⟩ : ∃ g ∈ D, Tendsto F (samples Ω) (𝓝 g) :=
    hD.ultrafilter_le_nhds ((sampler Ω).map F) (le_principal_iff.mpr (hu.mono hF))
  let p : Record Ω := ⟨𝓟 S ⊓ comap F (𝓝 g), inferInstance,
    le_inf (le_principal_iff.mpr hu) (tendsto_iff_comap.mp ht)⟩
  have hp : Tendsto F p.basis (𝓝 g) := tendsto_iff_comap.mpr inf_le_right
  have hS : S ∈ p.basis := le_principal_iff.mp inf_le_left
  let f t := if h : t ∈ Icc a b then g ⟨t, h⟩ else 0
  have hc : ContinuousOn f (Icc a b) := continuousOn_iff_continuous_domRestrict.mpr
    (g.continuous.congr fun t => by change _ = f t; unfold f; rw [dite_eq_left t.property])
  have hb t (htm : t ∈ Icc a b) : ToBC k p.basis (u · t) ⇑(f t) := by
    unfold f
    rw [dite_eq_left htm]
    exact ⟨_, _, hp.eval tendsto_const_nhds, mem_of_superset hS fun K h => he K h ⟨t, htm⟩, rfl⟩
  have hs t (htm : t ∈ Icc a b) : still Ω u t = ⇑(f t) :=
    funext fun x => (((hb t htm).mono p.sub).apply x).limUnder_eq
  exact ⟨(CxPer.of_buc hc (fun t h => by unfold f; rw [dite_eq_left h]; exact hper _ hg _)).congr hs,
    p, fun t htm => by rw [hs t htm]; exact hb t htm⟩

/-! ## Passing time integrals -/

namespace Record

lemma extract (p : Record I) {P : Set ℝ → Prop} (hP : ∀ᶠ K in samples I, P K) :
    ∃ K : ℕ → Set ℝ, (∀ n, P (K n)) ∧ Tendsto K atTop p.basis ∧
      (∀ᵐ t, t ∈ I → Tendsto K atTop (p.visit t)) := by
  obtain ⟨A, hA⟩ := p.basis.exists_antitone_basis
  obtain ⟨ε, hε, hE⟩ := ENNReal.exists_pos_sum_of_countable' (ε := ⊤) ENNReal.top_ne_zero ℕ
  have hk n : ∀ᶠ K in samples I, P K ∧ K ∈ A n ∧ volume (I \ K) < ε n :=
    hP.and (Eventually.and (p.sub (hA.mem n)) (sample_loss _ (hε n)))
  choose K hP hA' hε using fun n => (hk n).exists
  have ht := hA.tendsto hA'
  refine ⟨K, hP, ht, ?_⟩
  have hl : (∑' n, volume (I \ K n)) < ⊤ :=
    (ENNReal.tsum_le_tsum fun n => (hε n).le).trans_lt hE
  filter_upwards [ae_eventually_notMem hl.ne] with t het htI
  exact tendsto_inf.2 ⟨ht, tendsto_principal.mpr (het.mono fun n hn =>
    by_contra fun h => hn ⟨htI, h⟩)⟩

variable {a b : ℝ}

/-- Passing integral equations (at any spatial point). For the RHS, which
may depend on held data and spatial derivatives, it suffices to record
convergence at t over samples containing t. The uniform Lip bound on the
LHS paths supplies domination. -/
lemma integral [CompleteSpace E] (p : Record Ω) (hΩ : Icc a b ⊆ Ω)
    {U G : Set ℝ → ℝ → E} {u g : ℝ → E}
    (hu : ∀ t ∈ Icc a b, Tendsto (U · t) p.basis (𝓝 (u t)))
    (hg : ∀ t ∈ Icc a b, Tendsto (G · t) (p.visit t) (𝓝 (g t)))
    (hderiv : ∀ᶠ K in samples Ω, HasDerivR (U K) (G K) (Icc a b))
    (hlip : ∀ᶠ K in samples Ω, ∀ t ∈ Icc a b, ∀ s ∈ Icc a b,
      dist (U K t) (U K s) ≤ M * dist t s)
    {t} (ht : t ∈ Icc a b) :
    IntervalIntegrable g volume a t ∧ u t - u a = ∫ s in a..t, g s := by
  obtain ⟨K, hk, hp, hv⟩ := p.extract (hderiv.and hlip)
  have hi : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  refine integral_limit ht.1 (fun n => (hk n).1.mono hi)
    (fun n _ hs _ hr => (hk n).2 _ (hi hs) _ (hi hr))
    (fun s hs => (hu s (hi hs)).comp hp) ?_
  filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem measurableSet_Ioc] with s hv hs
  have hs := hi (Ioc_subset_Icc_self hs)
  exact (hg s hs).comp (hv (hΩ hs))

end Record

end
end Vorticity.Limit

end

end OAI.Analysis.IncompressibleFlow
