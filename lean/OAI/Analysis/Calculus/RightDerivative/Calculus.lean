module

public import OAI.Analysis.Calculus.RightDerivative.Definition
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue

/-! # Right continuous functions and right derivatives

`TimeR` is a convenient copy of the reals for right continuity arguments.

* A right continuous function into a metric space is continuous off a countable set,
  hence strongly measurable (also in the nonseparable case).
* `BRCOn` and `HistOn`: bounded histories, right continuous and a.e.-measurable respectively.
* Basic calculus with `HasDerivR`: norm/variation estimates, FTC both ways,
  glue arcs on consecutive closed intervals.
-/

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section
open Filter Set _root_.MeasureTheory
open scoped Topology

namespace RightDerivative
variable {I J : Set ℝ} {a b c : ℝ}

/-- The Sorgenfrey line for right continuity. (cf. mathlib's
`Counterexamples.SorgenfreyLine`; here using a wrapper with just a minimal topology API.) -/
structure TimeR where
  time : ℝ

namespace TimeR

instance : TopologicalSpace TimeR :=
  .mkOfNhds fun s => map mk (𝓝[≥] s.time)

theorem nhds_eq (s : TimeR) : 𝓝 s = map mk (𝓝[≥] s.time) := by
  apply TopologicalSpace.nhds_mkOfNhds
  · exact fun s A h => show s.time ∈ mk ⁻¹' A from
      mem_of_mem_nhdsWithin self_mem_Ici (mem_map.mp h)
  · intro s A h
    rw [eventually_map]
    obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (mem_map.mp h)
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_eventually_nhds.mpr hu).filter_mono nhdsWithin_le_nhds] with t ht hu
    exact mem_map.mpr (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨u, hu, (inter_subset_inter_right _ (Ici_subset_Ici.mpr ht)).trans hsub⟩)

instance : FirstCountableTopology TimeR :=
  ⟨fun s => by rw [nhds_eq]; infer_instance⟩

theorem nhdsWithin_eq (s : TimeR) (I : Set ℝ) :
    𝓝[time ⁻¹' I] s = map mk (𝓝[I ∩ Ici s.time] s.time) := by
  rw [nhdsWithin, nhds_eq, ← map_inf_principal_preimage, inter_comm, nhdsWithin_inter']
  rfl

@[fun_prop]
theorem continuous_time : Continuous time := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  rw [ContinuousAt, nhds_eq, tendsto_map'_iff]
  exact continuousWithinAt_id

variable {E : Type*} [TopologicalSpace E]

theorem continuousWithinAt_iff (f : TimeR → E) (s : TimeR) :
    ContinuousWithinAt f (time ⁻¹' I) s ↔
      ContinuousWithinAt (f ∘ mk) (I ∩ Ici s.time) s.time := by
  rw [ContinuousWithinAt, nhdsWithin_eq, tendsto_map'_iff]
  rfl

theorem continuousOn_time_iff {f : ℝ → E} :
    ContinuousOn (f ∘ time) (time ⁻¹' I) ↔ ContinuousOnR f I :=
  ⟨fun h t ht => (continuousWithinAt_iff _ (mk t)).mp (h (mk t) ht),
   fun h s hs => (continuousWithinAt_iff _ s).mpr (h _ hs)⟩

end TimeR

section ContinuousOnR
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {f g : ℝ → E}

theorem continuousOnR_of_continuousOn (h : ContinuousOn f I) : ContinuousOnR f I :=
  fun t ht => (h t ht).mono inter_subset_left

theorem ContinuousOnR.mono (h : ContinuousOnR f I) (hJI : J ⊆ I) : ContinuousOnR f J :=
  fun t ht => (h t (hJI ht)).mono (inter_subset_inter_left _ hJI)

theorem ContinuousOnR.congr (h : ContinuousOnR f I) (he : EqOn g f I) : ContinuousOnR g I :=
  fun t ht => (h t ht).congr (he.mono inter_subset_left) (he ht)

theorem ContinuousOnR.comp_time (h : ContinuousOnR f I) :
    ContinuousOn (f ∘ TimeR.time) (TimeR.time ⁻¹' I) :=
  TimeR.continuousOn_time_iff.mpr h

theorem continuous_comp_continuousOnR {L : E → F} (h : Continuous L)
    (hf : ContinuousOnR f I) : ContinuousOnR (L ∘ f) I :=
  fun t ht => h.continuousAt.comp_continuousWithinAt (hf t ht)

theorem ContinuousOnR.prodMk {g : ℝ → F} (hf : ContinuousOnR f I)
    (hg : ContinuousOnR g I) : ContinuousOnR (fun t => (f t, g t)) I :=
  fun t ht => (hf t ht).prodMk (hg t ht)

end ContinuousOnR

/-! ## Right continuity on half-open covers -/

/-- Closed for Sorgenfrey topology: contains points in its closure from the right. -/
def RightClosed (I : Set ℝ) := ∀ t, t ∈ closure (I ∩ Ici t) → t ∈ I

lemma rightClosed (hI : IsClosed I) : RightClosed I :=
  fun _ ht => closure_minimal inter_subset_left hI ht

lemma rightClosed_Ico : RightClosed (Ico a b) := by
  intro t ht
  obtain ⟨s, _, hs, hs'⟩ := mem_closure_iff_nhds.mp ht univ univ_mem
  exact ⟨closure_minimal (fun x hx => hx.1.1) isClosed_Ici ht, lt_of_le_of_lt hs' hs.2⟩

lemma rightClosed_compl_Ico : RightClosed (Ico a b)ᶜ := by
  intro t ht h
  obtain ⟨s, hs, hs', hs''⟩ := mem_closure_iff_nhds.mp ht _ (Iio_mem_nhds h.2)
  exact hs' ⟨h.1.trans hs'', hs⟩

private lemma RightClosed.tendsto (h : RightClosed I) {t : ℝ} {F : Type*}
    {f : ℝ → F} {l : Filter F}
    (ht : t ∈ I → Tendsto f (𝓝[I ∩ Ici t] t) l) : Tendsto f (𝓝[I ∩ Ici t] t) l := by
  by_cases h' : t ∈ closure (I ∩ Ici t)
  · exact ht (h t h')
  · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp h']
    exact tendsto_bot

lemma RightClosed.tendsto_union (hI : RightClosed I) (hJ : RightClosed J) {t : ℝ} {F : Type*}
    {f : ℝ → F} {l : Filter F}
    (hi : t ∈ I → Tendsto f (𝓝[I ∩ Ici t] t) l)
    (hj : t ∈ J → Tendsto f (𝓝[J ∩ Ici t] t) l) :
    Tendsto f (𝓝[(I ∪ J) ∩ Ici t] t) l := by
  rw [union_inter_distrib_right, nhdsWithin_union]
  exact (hI.tendsto hi).sup (hJ.tendsto hj)

theorem ContinuousOnR.union {F : Type*} [TopologicalSpace F] {f : ℝ → F}
    (hf : ContinuousOnR f I) (hg : ContinuousOnR f J)
    (hI : RightClosed I) (hJ : RightClosed J) :
    ContinuousOnR f (I ∪ J) :=
  fun t _ => hI.tendsto_union hJ (hf t) (hg t)

/-- Right continuity by pieces [a,c), [c,b); cf. `Calculus.RightDerivative.HasDerivR.join` for derivatives. -/
theorem ContinuousOnR.union_open {F : Type*} [TopologicalSpace F] {f : ℝ → F}
    (hf : ContinuousOnR f (Ico a c)) (hg : ContinuousOnR f (Ico c b)) :
    ContinuousOnR f (Ico a b) :=
  (hf.union hg rightClosed_Ico rightClosed_Ico).mono Ico_subset_Ico_union_Ico

/-! ## Measurability -/

section Measurability
variable {E : Type*} [PseudoMetricSpace E] {f : ℝ → E}

/-- Split the set of discontinuities into rational thresholds for the oscillation
around the value; points of each stratum are isolated from the right. -/
theorem ContinuousOnR.countable_not_continuousWithinAt (hf : ContinuousOnR f I) :
    {x ∈ I | ¬ ContinuousWithinAt f I x}.Countable := by
  let B (r : ℝ) := {x ∈ I | ¬ ∀ᶠ y in 𝓝[I] x, dist (f y) (f x) < r}
  have hB (r : ℝ) (hr : 0 < r) : (B r).Countable := by
    refine (countable_setOfPred_isolated_right_within (s := B r)).mono ?_
    intro x hx
    refine ⟨hx, eventually_false_iff_eq_bot.mp ?_⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp
      (Metric.tendsto_nhds.mp (hf x hx.1) _ (half_pos hr)))] with y hy
    rintro ⟨⟨hyI, hbad⟩, hxy : x < y⟩
    have hy' := hy.self_of_nhds ⟨hyI, hxy.le⟩
    apply hbad
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hy, le_mem_nhds hxy] with z hz hxz hzI
    exact (dist_triangle_right _ _ (f x)).trans_lt
      (add_halves r ▸ add_lt_add (hz ⟨hzI, hxz⟩) hy')
  refine (countable_iUnion fun n : ℕ => hB (1 / (n + 1)) (by positivity)).mono ?_
  rintro x ⟨hx, h⟩
  rw [ContinuousWithinAt, Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff] at h
  simp only [forall_const, not_forall] at h
  obtain ⟨n, h⟩ := h
  exact mem_iUnion.mpr ⟨n, hx, h⟩

theorem ContinuousOnR.stronglyMeasurable_restrict (hf : ContinuousOnR f I) :
    StronglyMeasurable (I.domRestrict f) := by
  apply StronglyMeasurable.of_countable_not_continuousAt
  refine (hf.countable_not_continuousWithinAt.preimage Subtype.val_injective).mono ?_
  intro x hx
  exact ⟨x.property, fun h => hx
    ((continuousWithinAt_iff_continuousAt_domRestrict _ x.property).mp h)⟩

theorem ContinuousOnR.aestronglyMeasurable (hf : ContinuousOnR f I) (hI : MeasurableSet I)
    {μ : Measure ℝ} : AEStronglyMeasurable f (μ.restrict I) := by
  rw [← map_comap_subtype_coe hI, (MeasurableEmbedding.subtype_coe hI).aestronglyMeasurable_map_iff]
  exact hf.stronglyMeasurable_restrict.aestronglyMeasurable

theorem ContinuousOnR.stronglyMeasurable (hf : ContinuousOnR f univ) : StronglyMeasurable f := by
  apply StronglyMeasurable.of_countable_not_continuousAt
  simpa [continuousWithinAt_univ] using hf.countable_not_continuousWithinAt

end Measurability

/-! ## Bounded histories -/

/-- Bounded and right continuous. -/
structure BRCOn {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (I : Set ℝ) : Prop where
  cont : ContinuousOnR f I
  bdd : ∃ M, ∀ t ∈ I, ‖f t‖ ≤ M

/-- History bounded everywhere and measurable modulo null sets. -/
structure HistOn {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (I : Set ℝ) : Prop where
  meas : AEStronglyMeasurable f (volume.restrict I)
  bdd : ∃ M, ∀ t ∈ I, ‖f t‖ ≤ M

section
variable {E : Type*} [NormedAddCommGroup E]
variable {f g : ℝ → E}

theorem BRCOn.mono (h : BRCOn f I) (hs : J ⊆ I) : BRCOn f J :=
  ⟨h.cont.mono hs, h.bdd.imp fun _ h _ ht => h _ (hs ht)⟩

theorem BRCOn.congr (h : BRCOn f I) (he : EqOn g f I) : BRCOn g I :=
  ⟨h.cont.congr he, h.bdd.imp fun _ h _ ht => he ht ▸ h _ ht⟩

theorem BRCOn.of_continuousOn (h : ContinuousOn f I) (hc : IsCompact I) : BRCOn f I :=
  ⟨continuousOnR_of_continuousOn h, hc.exists_bound_of_continuousOn h⟩

theorem BRCOn.const (x : E) : BRCOn (fun _ => x) I :=
  ⟨fun _ _ => continuousWithinAt_const, ‖x‖, fun _ _ => le_rfl⟩

theorem HistOn.mono (h : HistOn f I) (hs : J ⊆ I) : HistOn f J :=
  ⟨h.meas.mono_set hs, h.bdd.imp fun _ h _ ht => h _ (hs ht)⟩

theorem HistOn.congr (h : HistOn f I) (hI : MeasurableSet I)
    (he : EqOn g f I) : HistOn g I :=
  ⟨h.meas.congr (he.symm.aeEq_restrict hI),
    h.bdd.imp fun _ h _ ht => he ht ▸ h _ ht⟩

theorem BRCOn.histOn (h : BRCOn f I) (hI : MeasurableSet I) : HistOn f I :=
  ⟨h.cont.aestronglyMeasurable hI, h.bdd⟩

theorem HistOn.of_continuousOn (h : ContinuousOn f I) (hc : IsCompact I) : HistOn f I :=
  (BRCOn.of_continuousOn h hc).histOn hc.measurableSet

theorem HistOn.const (x : E) : HistOn (fun _ => x) I :=
  ⟨aestronglyMeasurable_const, ‖x‖, fun _ _ => le_rfl⟩

theorem HistOn.integrableOn (h : HistOn f I) (hc : IsCompact I) : IntegrableOn f I :=
  let ⟨M, hM⟩ := h.bdd
  IntegrableOn.of_bound hc.measure_lt_top h.meas M ((ae_restrict_mem hc.measurableSet).mono hM)

theorem HistOn.intervalIntegrable (h : HistOn f (Icc a b)) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (h.integrableOn isCompact_Icc)

theorem BRCOn.intervalIntegrable (h : BRCOn f (Icc a b)) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  (h.histOn measurableSet_Icc).intervalIntegrable hab

theorem ContinuousOnR.intervalIntegrable {f : ℝ → E} {B : ℝ}
    (hf : ContinuousOnR f (Icc a b)) (hab : a ≤ b)
    (hb : ∀ t ∈ Icc a b, ‖f t‖ ≤ B) :
    IntervalIntegrable f volume a b :=
  BRCOn.intervalIntegrable ⟨hf, _, hb⟩ hab

/-! ## Operations on paths -/

private theorem bdd_add (hf : ∃ M, ∀ t ∈ I, ‖f t‖ ≤ M) (hg : ∃ M, ∀ t ∈ I, ‖g t‖ ≤ M) :
    ∃ M, ∀ t ∈ I, ‖f t + g t‖ ≤ M :=
  let ⟨M, hM⟩ := hf
  let ⟨N, hN⟩ := hg
  ⟨M + N, fun _ ht => norm_add_le_of_le (hM _ ht) (hN _ ht)⟩

theorem HistOn.add (hf : HistOn f I) (hg : HistOn g I) : HistOn (fun t => f t + g t) I :=
  ⟨hf.meas.add hg.meas, bdd_add hf.bdd hg.bdd⟩

theorem BRCOn.add (hf : BRCOn f I) (hg : BRCOn g I) : BRCOn (fun t => f t + g t) I :=
  ⟨fun _ ht => (hf.cont _ ht).add (hg.cont _ ht), bdd_add hf.bdd hg.bdd⟩

theorem HistOn.neg (hf : HistOn f I) : HistOn (fun t => -f t) I :=
  ⟨hf.meas.neg, by simpa using hf.bdd⟩

theorem BRCOn.neg (hf : BRCOn f I) : BRCOn (fun t => -f t) I :=
  ⟨fun _ ht => (hf.cont _ ht).neg, by simpa using hf.bdd⟩

theorem HistOn.sub (hf : HistOn f I) (hg : HistOn g I) : HistOn (fun t => f t - g t) I := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem BRCOn.sub (hf : BRCOn f I) (hg : BRCOn g I) : BRCOn (fun t => f t - g t) I := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

variable {𝕜 F G : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
variable {g : ℝ → F}

private theorem bdd_map (hf : ∃ M, ∀ t ∈ I, ‖f t‖ ≤ M) (A : E →L[𝕜] F) :
    ∃ M, ∀ t ∈ I, ‖A (f t)‖ ≤ M :=
  let ⟨M, hM⟩ := hf
  ⟨‖A‖ * M, fun _ ht => A.le_opNorm_of_le (hM _ ht)⟩

theorem HistOn.map (hf : HistOn f I) (A : E →L[𝕜] F) : HistOn (fun t => A (f t)) I :=
  ⟨A.continuous.comp_aestronglyMeasurable hf.meas, bdd_map hf.bdd A⟩

theorem BRCOn.map (hf : BRCOn f I) (A : E →L[𝕜] F) : BRCOn (fun t => A (f t)) I :=
  ⟨continuous_comp_continuousOnR A.continuous hf.cont, bdd_map hf.bdd A⟩

private theorem bdd_bilin (hf : ∃ M, ∀ t ∈ I, ‖f t‖ ≤ M) (hg : ∃ M, ∀ t ∈ I, ‖g t‖ ≤ M)
    (B : E →L[𝕜] F →L[𝕜] G) :
    ∃ M, ∀ t ∈ I, ‖B (f t) (g t)‖ ≤ M :=
  let ⟨M, hM⟩ := hf
  let ⟨N, hN⟩ := hg
  ⟨‖B‖ * M * N, fun _ ht => B.le_of_opNorm₂_le_of_le le_rfl (hM _ ht) (hN _ ht)⟩

theorem HistOn.bilin (hf : HistOn f I) (hg : HistOn g I) (B : E →L[𝕜] F →L[𝕜] G) :
    HistOn (fun t => B (f t) (g t)) I :=
  ⟨B.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable (f := fun t => (f t, g t))
    (hf.meas.prodMk hg.meas), bdd_bilin hf.bdd hg.bdd B⟩

theorem BRCOn.bilin (hf : BRCOn f I) (hg : BRCOn g I) (B : E →L[𝕜] F →L[𝕜] G) :
    BRCOn (fun t => B (f t) (g t)) I :=
  ⟨fun _ ht => ((hf.map B).cont _ ht).clm_apply (hg.cont _ ht), bdd_bilin hf.bdd hg.bdd B⟩

end

/-! ## Right derivatives -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace HasDerivR
variable {f f' g g' : ℝ → E}

theorem mono (h : HasDerivR f f' I) (hJI : J ⊆ I) : HasDerivR f f' J where
  cont := h.cont.mono hJI
  deriv t ht := (h.deriv t (hJI ht)).mono (inter_subset_inter_left _ hJI)

theorem congr (h : HasDerivR f f' I) (he : EqOn g f I) (he' : EqOn g' f' I) :
    HasDerivR g g' I where
  cont := h.cont.congr he
  deriv t ht := he' ht ▸ (h.deriv t ht).congr (fun _ hs => he hs.1) (he ht)

theorem const (x : E) (I : Set ℝ) : HasDerivR (fun _ => x) 0 I where
  cont := continuousOn_const
  deriv _ _ := hasDerivWithinAt_const ..

theorem add (hf : HasDerivR f f' I) (hg : HasDerivR g g' I) :
    HasDerivR (f + g) (f' + g') I where
  cont := hf.cont.add hg.cont
  deriv t ht := (hf.deriv t ht).add (hg.deriv t ht)

theorem neg (hf : HasDerivR f f' I) : HasDerivR (-f) (-f') I where
  cont := hf.cont.neg
  deriv t ht := (hf.deriv t ht).neg

theorem sub (hf : HasDerivR f f' I) (hg : HasDerivR g g' I) :
    HasDerivR (f - g) (f' - g') I where
  cont := hf.cont.sub hg.cont
  deriv t ht := (hf.deriv t ht).sub (hg.deriv t ht)

theorem map (hf : HasDerivR f f' I) (L : E →L[ℝ] F) :
    HasDerivR (fun t => L (f t)) (fun t => L (f' t)) I where
  cont := L.continuous.comp_continuousOn hf.cont
  deriv t ht := L.hasFDerivAt.comp_hasDerivWithinAt t (hf.deriv t ht)

theorem prodMk {g g' : ℝ → F} (hf : HasDerivR f f' I) (hg : HasDerivR g g' I) :
    HasDerivR (fun t => (f t, g t)) (fun t => (f' t, g' t)) I where
  cont := hf.cont.prodMk hg.cont
  deriv t ht := (hf.deriv t ht).prodMk (hg.deriv t ht)

theorem bilin {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g g' : ℝ → F}
    (hf : HasDerivR f f' I) (hg : HasDerivR g g' I)
    (B : E →L[ℝ] F →L[ℝ] G) :
    HasDerivR (fun t => B (f t) (g t))
      (fun t => B (f' t) (g t) + B (f t) (g' t)) I :=
  let h := hf.map B
  ⟨h.cont.clm_apply hg.cont, fun t ht => (h.deriv t ht).clm_apply (hg.deriv t ht)⟩

-- On [a,b], equivalent to continuity plus right derivative on [a,b).

theorem right (hf : HasDerivR f f' (Icc a b)) {t : ℝ} (ht : t ∈ Ico a b) :
    HasDerivWithinAt f (f' t) (Ici t) t := by
  apply (hf.deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Iic b, Iic_mem_nhds ht.2, fun s hs => ⟨⟨ht.1.trans hs.2, hs.1⟩, hs.2⟩⟩

theorem of_right (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t) :
    HasDerivR f f' (Icc a b) where
  cont := hc
  deriv t ht := by
    rcases ht.2.lt_or_eq with h | rfl
    · exact (hd t ⟨ht.1, h⟩).mono inter_subset_right
    · apply HasFDerivWithinAt.of_subsingleton
      exact fun x hx y hy => le_antisymm (hx.1.2.trans hy.2) (hy.1.2.trans hx.2)

/-- No compatibility condition on derivatives needed at the joint; the right
piece dictates the derivative there (see also `congr_Ico`). -/
theorem join (h : HasDerivR f f' (Icc a c)) (g : HasDerivR f f' (Icc c b)) :
    HasDerivR f f' (Icc a b) := by
  refine .of_right ((h.cont.union_of_isClosed g.cont isClosed_Icc isClosed_Icc).mono
    Icc_subset_Icc_union_Icc) ?_
  intro t ht
  rcases lt_or_ge t c with l | l
  · exact h.right ⟨ht.1, l⟩
  · exact g.right ⟨l, ht.2⟩

theorem congr_Ico
    (h : HasDerivR f f' (Icc a b)) (he : EqOn g f (Icc a b)) (he' : EqOn g' f' (Ico a b)) :
    HasDerivR g g' (Icc a b) := by
  refine (HasDerivR.of_right h.cont (f' := g') ?_).congr he (eqOn_refl ..)
  intro t ht
  rw [he' ht]
  exact h.right ht

/-! Variation bound from right derivatives -/
variable {C t s : ℝ}

theorem norm_sub_left (hf : HasDerivR f f' (Icc a b))
    (bound : ∀ x ∈ Ico a b, ‖f' x‖ ≤ C)
    (ht : t ∈ Icc a b) : ‖f t - f a‖ ≤ C * (t - a) :=
  norm_image_sub_le_of_norm_deriv_right_le_segment hf.cont (fun _ => hf.right) bound t ht

theorem norm_sub (hf : HasDerivR f f' (Icc a b))
    (bound : ∀ x ∈ Ico a b, ‖f' x‖ ≤ C)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) : ‖f t - f s‖ ≤ C * |t - s| := by
  wlog h : s ≤ t generalizing s t
  · rw [norm_sub_rev, abs_sub_comm]
    exact this hs ht (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact (hf.mono (Icc_subset_Icc hs.1 ht.2)).norm_sub_left
    (fun x hx => bound x (Ico_subset_Ico hs.1 ht.2 hx)) ⟨h, le_rfl⟩

theorem increment (h : HasDerivR f f' (Icc a b)) {v : E} (hle : a ≤ b)
    (hv : ∀ t ∈ Ico a b, ‖f' t - v‖ ≤ C) :
    ‖f b - f a - (b - a) • v‖ ≤ C * (b - a) := by
  have g : HasDerivR (fun t => t • v) (fun _ => v) (Icc a b) :=
    ⟨continuousOn_id.smul continuousOn_const, fun t _ => by
      simpa using (hasDerivWithinAt_id t _).smul_const v⟩
  rw [sub_smul, sub_sub_sub_comm]
  exact (h.sub g).norm_sub_left hv (right_mem_Icc.mpr hle)

theorem eqOn_of_same_deriv
    (hf : HasDerivR f f' (Icc a b)) (hg : HasDerivR g g' (Icc a b))
    (h : EqOn f' g' (Ico a b)) (hi : f a = g a) :
    EqOn f g (Icc a b) :=
  fun _ => eq_of_has_deriv_right_eq (fun _ => hf.right) (fun _ ht => h ht ▸ hg.right ht)
    hf.cont hg.cont hi _

theorem of_empty (h : I = ∅) :
    HasDerivR f f' I := by
  subst I
  exact ⟨continuousOn_empty _, fun _ ht => ht.elim⟩

/-! FTC -/
variable [CompleteSpace E]

theorem integral_eq_sub (hf : HasDerivR f f' (Icc a b)) (hab : a ≤ b)
    (hi : IntervalIntegrable f' volume a b) :
    ∫ t in a..b, f' t = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hf.cont
    (fun _ ht => (hf.right (Ioo_subset_Ico_self ht)).mono Ioi_subset_Ici_self) hi

end HasDerivR

theorem ContinuousOnR.hasDerivR_integral [CompleteSpace E] {f : ℝ → E}
    (hf : ContinuousOnR f (Icc a b)) (hi : IntervalIntegrable f volume a b) :
    HasDerivR (fun t => ∫ s in a..t, f s) f (Icc a b) where
  cont := (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc).mono
    Icc_subset_uIcc
  deriv t ht := by
    have : Fact (t ∈ Icc t b) := ⟨⟨le_rfl, ht.2⟩⟩
    have he : Icc a b ∩ Ici t = Icc t b :=
      Set.Subset.antisymm (fun _ h => ⟨h.2, h.1.2⟩)
        (fun _ h => ⟨⟨ht.1.trans h.1, h.2⟩, h.1⟩)
    rw [he]
    apply intervalIntegral.integral_hasDerivWithinAt_right
    · exact hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
    · exact ⟨Icc t b, self_mem_nhdsWithin,
        (hf.mono (Icc_subset_Icc ht.1 le_rfl)).aestronglyMeasurable measurableSet_Icc⟩
    · exact he ▸ hf t ht

theorem BRCOn.exists_primitive [CompleteSpace E] {f : ℝ → E} (hf : BRCOn f (Icc a b)) (c : E) :
    ∃ u, HasDerivR u f (Icc a b) ∧ u a = c := by
  refine ⟨fun t => c + ∫ s in a..t, f s, ?_, by simp⟩
  by_cases hab : a ≤ b
  · have h := hf.cont.hasDerivR_integral (hf.intervalIntegrable hab)
    simpa only [zero_add] using! (HasDerivR.const c _).add h
  · exact .of_empty (Icc_eq_empty hab)

/-! ## Pointwise API -/

namespace HasDtR
variable {X : Type*} {f f' g g' : ℝ → X → E}

theorem mono (h : HasDtR f f' I) (hJI : J ⊆ I) : HasDtR f f' J :=
  fun x => (h x).mono hJI

theorem congr (h : HasDtR f f' I) (he : EqOn g f I) (he' : EqOn g' f' I) :
    HasDtR g g' I :=
  fun x => (h x).congr (fun _ ht => congrFun (he ht) x) (fun _ ht => congrFun (he' ht) x)

theorem const (g : X → E) (I : Set ℝ) : HasDtR (fun _ => g) 0 I :=
  fun x => HasDerivR.const (g x) I

theorem add (hf : HasDtR f f' I) (hg : HasDtR g g' I) :
    HasDtR (f + g) (f' + g') I :=
  fun x => (hf x).add (hg x)

theorem neg (hf : HasDtR f f' I) : HasDtR (-f) (-f') I :=
  fun x => (hf x).neg

theorem sub (hf : HasDtR f f' I) (hg : HasDtR g g' I) :
    HasDtR (f - g) (f' - g') I :=
  fun x => (hf x).sub (hg x)

theorem map (hf : HasDtR f f' I) (L : E →L[ℝ] F) :
    HasDtR (fun t x => L (f t x)) (fun t x => L (f' t x)) I :=
  fun x => (hf x).map L

theorem join (h : HasDtR f f' (Icc a c)) (g : HasDtR f f' (Icc c b)) :
    HasDtR f f' (Icc a b) :=
  fun x => (h x).join (g x)

theorem congr_Ico
    (h : HasDtR f f' (Icc a b)) (he : EqOn g f (Icc a b)) (he' : EqOn g' f' (Ico a b)) :
    HasDtR g g' (Icc a b) :=
  fun x => (h x).congr_Ico (fun _ ht => congrFun (he ht) x) (fun _ ht => congrFun (he' ht) x)

end HasDtR
end RightDerivative

end

end OAI.Analysis.Calculus
