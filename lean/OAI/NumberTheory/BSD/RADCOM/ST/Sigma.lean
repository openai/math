module
public import OAI.NumberTheory.BSD.RADCOM.ST.ExcessDefs
public import OAI.NumberTheory.BSD.RADCOM.ST.RotationFacts
public import OAI.NumberTheory.BSD.RADCOM.ST.Vague
import OAI.NumberTheory.BSD.RADCOM.ST.PNT

/-!
# Vague ultralimit of prime windows and the excess locus
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM

namespace Rotation
variable {B : EvalBase} {G : QGroup} (R : Rotation B G)

private lemma window_logWindow {s : Set ℝ} (hm : MeasurableSet s)
    (hb : Bornology.IsBounded s) :
    ∀ᶠ n in atTop, (R.window n).real (Z.t ⁻¹' s) = ∑ p ∈ logWindow n s, pWeight p := by
  classical
  filter_upwards [eventually_logWindow hb.bddBelow
    (show ∀ᶠ p in cofinite, p ∈ B.good from B.cofinite)] with n hn
  have step :
      R.window n (Z.t ⁻¹' s) =
      ∑' p : B.good, if p.val ∈ logWindow n s then ENNReal.ofReal (pWeight p) else 0 := by
    rw [window, Measure.map_apply (R.measurable_θ n) (Z.measurable_t hm), B.β_apply]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : logPrime p - n ∈ s <;>
      simp [Set.preimage, mem_logWindow hb.bddAbove, hp]
  let f (p : Nat.Primes) := if p ∈ logWindow n s then ENNReal.ofReal (pWeight p) else 0
  have supp : support f ⊆ B.good := fun p hp ↦ hn p (by_contra fun hp' ↦ hp (ite_eq_right hp'))
  rw [Measure.real, step, tsum_subtype_eq_of_support_subset supp,
    tsum_eq_sum (s := logWindow n s) (fun _ hp ↦ ite_eq_right hp)]
  rw [Finset.sum_congr (g := fun p ↦ ENNReal.ofReal (pWeight p)) rfl (fun _ hp ↦ ite_eq_left hp),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (pWeight_pos _).le]

lemma tendsto_window_time {s : Set ℝ} (hm : MeasurableSet s)
    (hb : Bornology.IsBounded s) (h0 : volume (frontier s) = 0) :
    Tendsto (fun n ↦ (R.window n).real (Z.t ⁻¹' s)) atTop (𝓝 (volume.real s)) := by
  have h := logDensity_pWeight hm hb h0
  rw [mul_one] at h
  exact h.congr' ((R.window_logWindow hm hb).mono (fun _ ↦ Eq.symm))

lemma vague_window_time :
    VagueTendsto (fun n ↦ Measure.map Z.t (R.window n)) atTop volume := by
  have fin (n) := VagueTendsto.finite_map (ν := R.window n) Z.isProperMap_t
  refine VagueTendsto.of_Ioc fun a b hab ↦ ?_
  simpa only [Measure.real, Measure.map_apply Z.measurable_t measurableSet_Ioc]
    using R.tendsto_window_time measurableSet_Ioc (Metric.isBounded_Ioc a b)
      (LogDensity.null_frontier_interval Ioo_subset_Ioc_self Ioc_subset_Icc_self)

lemma vague_σ {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) :
    VagueTendsto R.window U (R.σ U) := by
  have hx : ∃ μ, IsFiniteMeasureOnCompacts μ ∧ VagueTendsto R.window U μ := by
    refine VagueTendsto.exists_limit U fun K hK ↦ ?_
    obtain ⟨a,ha⟩ := hK.bddBelow_image Z.continuous_t.continuousOn
    obtain ⟨b,hb⟩ := hK.bddAbove_image Z.continuous_t.continuousOn
    have ht := R.tendsto_window_time measurableSet_Icc (Metric.isBounded_Icc a b)
      (LogDensity.null_frontier_interval Ioo_subset_Icc_self Subset.rfl)
    obtain ⟨c,hc⟩ := exists_gt (volume.real (Icc a b))
    exact ⟨c, ((ht.mono_left hU).eventually (gt_mem_nhds hc)).mono fun _ hi ↦ le_trans
      (measureReal_mono (show K ⊆ Z.t ⁻¹' Icc a b from fun _ hx ↦ ⟨ha ⟨_,hx,rfl⟩, hb ⟨_,hx,rfl⟩⟩)
        (Z.isCompact_t isCompact_Icc).measure_lt_top.ne) hi.le⟩
  rw [σ, dite_eq_left hx]
  exact hx.choose_spec.2

lemma σ_time {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) :
    MeasurePreserving Z.t (R.σ U) volume := by
  have := VagueTendsto.finite_map (ν := R.σ U) Z.isProperMap_t
  exact ⟨Z.measurable_t, ((R.vague_σ hU).map Z.isProperMap_t).unique
    (R.vague_window_time.mono hU)⟩

lemma haar_iff :
    R.Haar ↔ ∀ U : Ultrafilter ℝ, U.toFilter ≤ atTop → R.σ U = kappa G :=
  ⟨fun h _ hU ↦ (R.vague_σ hU).unique (VagueTendsto.mono h hU),
   fun h ↦ VagueTendsto.of_ultrafilter fun U hU ↦ h U hU ▸ R.vague_σ hU⟩

lemma Haar.σ_eq {R : Rotation B G} (h : R.Haar) {U : Ultrafilter ℝ}
    (hU : U.toFilter ≤ atTop) : R.σ U = kappa G :=
  (haar_iff _).mp h U hU

lemma support_σ_phase {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop)
    {s : Set G} (hs : IsClosed s) (hh : ∀ p ω, R.h p ω ∈ s) :
    (R.σ U).support ⊆ Z.g ⁻¹' s := by
  have hc := hs.preimage Z.continuous_g
  refine Measure.support_subset_of_isClosed hc
    ((R.vague_σ hU).ae_closed hc (Eventually.of_forall fun n ↦ ?_))
  rw [mem_ae_iff, window, Measure.map_apply (R.measurable_θ _) hc.measurableSet.compl]
  simp [Set.preimage, hh]

lemma haar_subsingleton [Subsingleton G] : R.Haar := by
  rw [haar_iff]
  intro U hU
  have hid : Z.tau ∘ Z.t = (id : Z G → Z G) :=
    funext fun z ↦ Z.ext rfl (Subsingleton.elim _ _)
  have back (μ : Measure (Z G)) (h : MeasurePreserving Z.t μ volume) :
      Measure.map Z.tau volume = μ := by
    rw [← h.map_eq, Measure.map_map Z.continuous_tau.measurable Z.measurable_t, hid,
      Measure.map_id]
  rw [← back _ (R.σ_time hU), back _ kappa_time]

lemma integrable_div (U) (P : Profile G) (z : Z G) :
    Integrable (fun y ↦ P (z / y)) (R.σ U) :=
  (P.pull (Homeomorph.divLeft z)).integrable' _

lemma excess_mono {U w} {P Q : Profile G} (h : P ≤ Q) :
    R.Excess U w P ⊆ R.Excess U w Q :=
  fun z hz ↦ lt_of_lt_of_le hz
    (integral_mono (R.integrable_div U P z) (R.integrable_div U Q z) (fun _ ↦ h _))

lemma continuous_integral_div (U) {P : Profile G} (hc : Continuous P) :
    Continuous (fun z ↦ ∫ y, P (z / y) ∂(R.σ U)) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  obtain ⟨K,hK,hz⟩ := exists_compact_mem_nhds z
  have hL := (P.hasCompactSupport.prod hK).image (continuous_fst.inv.mul continuous_snd)
  refine ContinuousOn.continuousAt (continuousOn_integral_of_compact_support
    hL ((hc.comp (continuous_fst.div' continuous_snd)).continuousOn) ?_) hz
  intro p x hp hx
  by_contra h
  exact hx ⟨(p / x, p), ⟨subset_closure h, hp⟩, by simp⟩

lemma isOpen_excess (U) (w) {P : Profile G} (hc : Continuous P) :
    IsOpen (R.Excess U w P) :=
  isOpen_lt continuous_const (R.continuous_integral_div U hc)

lemma Haar.mem_excess_iff {R : Rotation B G} (h : R.Haar) {U : Ultrafilter ℝ}
    (hU : U.toFilter ≤ atTop) {w} {P : Profile G} {z : Z G} :
    z ∈ R.Excess U w P ↔ w < P.mass := by
  rw [mem_excess, h.σ_eq hU, integral_div_left_eq_self]
  rfl

lemma Haar.excessKill {R : Rotation B G} (h : R.Haar) {U : Ultrafilter ℝ}
    (hU : U.toFilter ≤ atTop) {w r} (kill : R.BandKill U w r) :
    R.ExcessKill U w r :=
  fun P hc ⟨_,hz⟩ ↦ kill P hc fun _ _ ↦
    (h.mem_excess_iff hU).mpr ((h.mem_excess_iff hU).mp hz)

end Rotation
end OAI.NumberTheory.BSD.RADCOM
