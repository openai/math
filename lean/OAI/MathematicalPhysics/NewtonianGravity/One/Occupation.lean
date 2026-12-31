module

public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Level
public import OAI.MathematicalPhysics.NewtonianGravity.One.Probes
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Disintegration
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Funding probes by occupation: proof

First, an occupation estimate in fixed units. We may start on any
measurable seed patch returning only within bounded duration; anomalous
states are covered by countably many such patches. A Fubini slice at fixed
(time, dummy) is bounded by a time translate intersected with our target
slice. Fubini again and the return-duration bound charge occupation to
joint-level volume.

Rescale to a given speed and choose a tax. The unsafe region in
phase × dummy: coming in under budget at some probe target, i.e.,
hitting the union of all under-budget targets (also include a
time-reversed test). By nesting we effectively need just one
such target per probe and orientation.

If the trajectory has occupation less than one in the unsafe region,
in rescaled time, any positive-duration interval in scope
yields a safe sample with dummy bounded by the reciprocal
interval length. This property ("solvency") holds outside a set
of seeds with volume charged to the tax on any patch as above.

Key results: finite-time bound (`cost`), across-scale almost
sure guarantee on anomalous seeds (`ae_solvent`), and conversion to
the cloud lower bounds of `Probes` (`USolvent.scale` etc.).
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace OAI.MathematicalPhysics.NewtonianGravity.One

/-- Scaling exponent for flux on joint volumes. -/
@[expose] public def jointExp (n d : ℕ) : ℤ :=
  (d : ℤ) * (n - 1 : ℤ) - 1 - bivDim d

namespace Occupation

/-! ## The occupation bound-by-volume -/

section Flow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def hits (X : VF E) (window : Set ℝ) (T : Set (E × ℝ)) : Set (E × ℝ × ℝ) :=
  {p | (p.2.1 ∈ X.times p.1 ∧ p.2.1 ∈ window) ∧ (X.flow p.2.1 p.1, p.2.2) ∈ T}

def VisitCap (X : VF E) (window : Set ℝ) (S : Set E) (D : ℝ) : Prop :=
  ∀ y, volume {t | (-t ∈ X.times y ∧ t ∈ window) ∧ X.flow (-t) y ∈ S} ≤ ENNReal.ofReal D

theorem visit_bound (X : VF E) {window : Set ℝ} {S : Set E} {D : ℝ}
    (hn : ∀ z ∈ S, ∀ t ∈ X.times z, D ≤ t → X.flow t z ∉ S) :
    VisitCap X window S D := by
  intro y
  let visits := {t | (-t ∈ X.times y ∧ t ∈ window) ∧ X.flow (-t) y ∈ S}
  have bound {a} (ha : a ∈ visits) {b} (hb : b ∈ visits) : a - b < D := by
    obtain ⟨ht, he⟩ := X.flow_sub_pair ha.1.1 hb.1.1
    rw [neg_sub_neg] at ht he
    exact lt_of_not_ge fun h => hn _ ha.2 _ ht h (he.symm ▸ hb.2)
  refine (Real.volume_le_diam visits).trans (Metric.ediam_le fun a ha b hb => ?_)
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal (abs_le'.mpr ⟨(bound ha hb).le, ?_⟩)
  rw [neg_sub]
  exact (bound hb ha).le

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

theorem measurableSet_hits (X : VF E) {window : Set ℝ} (hw : MeasurableSet window)
    {T : Set (E × ℝ)} (hT : MeasurableSet T) :
    MeasurableSet (hits X window T) :=
  have hp : Measurable (fun p : E × ℝ × ℝ => (p.2.1, p.1)) :=
    measurable_snd.fst.prodMk measurable_fst
  ((hp X.isOpen_domain.measurableSet).inter (measurable_snd.fst hw)).inter
    (((X.measurable_flow.comp hp).prodMk measurable_snd.snd) hT)

-- Fubini in the seed × (time × dummy). Keep time and dummy,
-- replacing just the seed by the current phase.
theorem lintegral_hits (X : VF E) (μ : Measure E) [SFinite μ]
    (hc : ∀ t, Carries μ μ (X.flow t) (X.source t))
    {T : Set (E × ℝ)} (hT : MeasurableSet T) {S : Set E} (hS : MeasurableSet S)
    {window : Set ℝ} (hw : MeasurableSet window) {D : ℝ} (hn : VisitCap X window S D) :
    (∫⁻ x in S, volume (Prod.mk x ⁻¹' hits X window T) ∂μ) ≤
      ENNReal.ofReal D * μ.prod volume T := by
  let B := {p : E × ℝ × ℝ | ((-p.2.1 ∈ X.times p.1 ∧ p.2.1 ∈ window) ∧ X.flow (-p.2.1) p.1 ∈ S) ∧
    (p.1, p.2.2) ∈ T}
  have hB : MeasurableSet B :=
    have hp : Measurable (fun p : E × ℝ × ℝ => (-p.2.1, p.1)) :=
      measurable_snd.fst.neg.prodMk measurable_fst
    (((hp X.isOpen_domain.measurableSet).inter (measurable_snd.fst hw)).inter
        ((X.measurable_flow.comp hp) hS)).inter
      ((measurable_fst.prodMk measurable_snd.snd) hT)
  have hA := measurableSet_hits X hw hT
  refine le_trans (b := μ.prod volume B) ?_ ?_
  · rw [← Measure.prod_apply hA, Measure.prod_apply_symm hA, Measure.prod_apply_symm hB]
    refine lintegral_mono fun p => ?_
    rw [Measure.restrict_apply' hS,
      ← (hc p.1).measure_image_of_subset (fun _ hx => hx.1.1.1)]
    apply measure_mono
    rintro _ ⟨x, ⟨⟨hx, ht⟩, hs⟩, rfl⟩
    obtain ⟨hu, he⟩ := X.neg_pair hx.1
    exact ⟨⟨⟨hu, hx.2⟩, he.symm ▸ hs⟩, ht⟩
  · rw [Measure.prod_apply hB, Measure.prod_apply hT,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    let visits := {t | (-t ∈ X.times y ∧ t ∈ window) ∧ X.flow (-t) y ∈ S}
    change volume.prod volume (visits ×ˢ (Prod.mk y ⁻¹' T)) ≤ _
    rw [Measure.prod_prod]
    exact mul_le_mul_left (hn y) _

end Flow

variable {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι}

-- Cover anomalous seeds by countably many such sets S.
theorem ae_escape (l : Level d) {P : Phase ι d → Prop}
    (h : ∀ (S : Set (Phase ι d)) (D : ℝ), MeasurableSet S →
      VisitCap (m.vf d) univ S D → ∀ᵐ z ∂(m.vol l).restrict S, P z) :
    ∀ᵐ z ∂m.vol l, m.Anomalous .future z → P z := by
  let X := m.vf d
  let U (n : ℕ) := {z : Phase ι d | diameter z.1 < (n : ℝ)}
  let S (n : ℕ) := U n \ ⋃ t : ℝ, ⋃ (_ : n ≤ t), (X.source t ∩ X.flow t ⁻¹' U n)
  have patch (n) : ∀ᵐ z ∂m.vol l, z ∈ S n → P z := by
    have hu : IsOpen (U n) :=
      isOpen_lt (continuous_diameter.comp continuous_fst) continuous_const
    have hs : MeasurableSet (S n) :=
      hu.measurableSet.diff (isOpen_iUnion fun t => isOpen_iUnion fun _ =>
        (X.continuousOn_flow_const t).isOpen_inter_preimage (X.isOpen_source t) hu).measurableSet
    refine (ae_restrict_iff' hs).mp (h _ n hs (visit_bound _ fun z hz t ht he hr => ?_))
    exact hz.2 (mem_iUnion₂.mpr ⟨t, he, ht, hr.1⟩)
  refine (ae_all_iff.mpr patch).mono fun z hz ha => ?_
  have hlate : ∀ᶠ t in atTop, t ∈ X.times z → t ≤ diameter (X.flow t z).1 := by
    rcases ha with hu | he
    · exact ((eventually_gt_atTop 0).and (hu.2.2.eventually (eventually_ge_atTop 1))).mono
        fun _ ht _ => (one_le_div₀ ht.1).mp ht.2
    · refine ((eventually_ge_atTop 0).and
        (eventually_ge_atTop (X.life .future z).toReal)).mono fun _ ht ht' => ?_
      exact (((X.time_mem_times .future ht.1).mp ht').not_ge
        ((ENNReal.le_ofReal_iff_toReal_le he.2.1 ht.1).mpr ht.2)).elim
  obtain ⟨b, hb⟩ := eventually_atTop.mp hlate
  obtain ⟨n, hn⟩ := exists_nat_gt (max b (diameter z.1))
  refine hz n ⟨(max_lt_iff.mp hn).2, fun h => ?_⟩
  obtain ⟨t, ht, hud, huv⟩ := mem_iUnion₂.mp h
  exact (ht.trans (hb t ((max_lt_iff.mp hn).1.le.trans ht) hud)).not_gt huv

/-! ## One scale -/

-- A nesting trick. Discard cheap targets of all the probes.
theorem discard {X K : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X)
    [Fintype K] (P : K → ℝ → Set X)
    (ho : ∀ k r, IsOpen (P k r)) (hm : ∀ k, Monotone (P k))
    (a : ℝ≥0∞) :
    ∃ T, IsOpen T ∧ μ T ≤ Fintype.card K * a ∧
      ∀ x ∉ T, ∀ k r, x ∈ P k r → a < μ (P k r) := by
  let U (k : K) := ⋃ r : {r // μ (P k r) ≤ a}, P k r
  refine ⟨⋃ k, U k, isOpen_iUnion fun _ => isOpen_iUnion fun _ => ho _ _, ?_, ?_⟩
  · refine (measure_iUnion_le U).trans ?_
    rw [tsum_fintype, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k _ => ?_
    obtain ⟨s, hs, he⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun r : {r // μ (P k r) ≤ a} => P k r) (fun _ => ho _ _)
    have := hs.to_subtype
    have h : Monotone (fun r : s => P k r.val) := fun _ _ hr => hm k hr
    rw [show U k = _ from he.symm, ← iUnion_subtype (s := fun r : s => P k r.val), h.measure_iUnion]
    exact iSup_le fun r => r.val.property
  · intro x hx k r hr
    exact lt_of_not_ge fun h => hx <| mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨⟨r, h⟩, hr⟩⟩

open ENNReal (ofReal)

def carryDummy {X : Type} (f : X → X) (p : X × ℝ) := (f p.1, p.2)

theorem area_pre_le {l l' : Level d} {L : Phase ι d →L[ℝ] Phase ι d} {a : ℝ}
    (h : LevelTransform m l m l' L a) {T : Set (Phase ι d × ℝ)} (hT : IsOpen T) :
    ofReal a * (m.vol l).prod volume (carryDummy L ⁻¹' T) ≤ (m.vol l').prod volume T := by
  have hc : Continuous (carryDummy L) :=
    (L.continuous.comp continuous_fst).prodMk continuous_snd
  rw [Measure.prod_apply_symm (hT.preimage hc).measurableSet,
    Measure.prod_apply_symm hT.measurableSet,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← h.vol_image]
  exact measure_mono (image_subset_iff.mpr Subset.rfl)

def jointArea (m : Mass ι) (e : ℝ) (j : Biv d) (T : Set (Phase ι d × ℝ)) : ℝ≥0∞ :=
  (m.vol (.joint e j)).prod volume T

-- If the preimage beats the physical-volume threshold tax/w³,
-- this target beats the scaled-volume threshold.
theorem high_area (m : Mass ι) (e : ℝ) (j : Biv d)
    {w tax : ℝ} (hw : 0 < w) {T : Set (Phase ι d × ℝ)} (hT : IsOpen T)
    (h : ofReal (tax / w ^ 3) < jointArea m e j (carryDummy (similarity w) ⁻¹' T)) :
    ofReal (tax * w ^ jointExp (Fintype.card ι) d) <
      jointArea m (e / w ^ 2) (w • j) T := by
  let n := (Level.joint e j).volExponent (Fintype.card ι)
  have hx : jointExp (Fintype.card ι) d = n - 3 := by
    simp only [n, Level.volExponent, jointExp]
    omega
  have hp : 0 < w ^ n := zpow_pos hw _
  rw [hx, zpow_sub₀ hw.ne']
  change ofReal (tax * (w ^ n / w ^ (3 : ℕ))) < _
  rw [mul_div_assoc', mul_comm tax, mul_div_assoc, ENNReal.ofReal_mul hp.le]
  exact (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top h).trans_le (area_pre_le (m.transform_similarity _ hw) hT)

-- Secure sample: every probe target containing it has high area.
def secure (m : Mass ι) (B : ℝ)
    (P : Probe (Phase ι d × ℝ)) (z : Phase ι d) (u : ℝ) : Prop :=
  ∀ r, (z, u) ∈ P.hit r → ofReal B < jointArea m (m.H z) (m.J z) (P.hit r)

variable {κ : Type}

-- Pull back both forward and reversed tests before discarding,
-- then scale the prices.
theorem discard_scale [Fintype κ] (m : Mass ι) (e : ℝ) (j : Biv d)
    {w tax : ℝ} (hw : 0 < w) (P : κ → Probe (Phase ι d × ℝ)) :
    ∃ T, IsOpen T ∧
      ofReal (w ^ 3) * jointArea m e j T ≤ ofReal (Fintype.card (Bool × κ) * tax) ∧
      ∀ p ∉ T, m.H p.1 = e → m.J p.1 = j → ∀ k,
        let B := tax * w ^ jointExp (Fintype.card ι) d
        let x := similarity w p.1
        secure m B (P k) x p.2 ∧ secure m B (P k) (reversePhase x) p.2 := by
  let R : Bool → Phase ι d × ℝ → Phase ι d × ℝ
    | false => id
    | true => carryDummy reversePhase
  have hR : ∀ b, Continuous (R b)
    | false => continuous_id
    | true => (reversePhase.continuous.comp continuous_fst).prodMk continuous_snd
  let S : Phase ι d × ℝ → Phase ι d × ℝ := carryDummy (similarity w)
  have hS : Continuous S :=
    ((similarity w).continuous.comp continuous_fst).prodMk continuous_snd
  obtain ⟨T, ho, hc, hi⟩ := discard ((m.vol (.joint e j)).prod volume)
    (fun k : Bool × κ => fun r => S ⁻¹' (R k.1 ⁻¹' (P k.2).hit r))
    (fun _ _ => (((P _).isOpen _).preimage (hR _)).preimage hS)
    (fun _ _ _ hrs => preimage_mono (preimage_mono ((P _).mono hrs)))
    (ofReal (tax / w ^ 3))
  refine ⟨T, ho, (mul_le_mul_right hc _).trans_eq ?_, ?_⟩
  · have hp := pow_pos hw 3
    rw [mul_left_comm, ← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ tax hp.ne',
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  intro x hx he hj k
  simp only [secure, Mass.H_reversePhase, Mass.J_reversePhase,
    Mass.H_similarity, Mass.J_similarity, he, hj, ← div_eq_inv_mul]
  constructor
  · exact fun r hr => high_area m e j hw ((P k).isOpen _) (hi x hx (false, k) r hr)
  · intro r hr
    have h := area_pre_le (m.transform_reverse (.joint (e / w ^ 2) (w • j)))
      ((P k).isOpen r)
    rw [ENNReal.ofReal_one, one_mul] at h
    exact (high_area m e j hw (((P k).isOpen r).preimage (hR true))
      (hi x hx (true, k) r hr)).trans_le h

/-! ## Sampling and its cost -/

/-- The standard sampling guarantee. With speed scale `w`, probes
in scaled coordinates, and tax measured in unscaled flux units,
every positive-duration interval of ordinary orbit times in
the window has a sample secure at all the probes.
We need this even facing backwards on the sampled motion, for use
with time-reversed dynamics. -/
public def Solvent (m : Mass ι) (window : Set ℝ) (w tax : ℝ)
    (P : κ → Probe (Phase ι d × ℝ)) (z : Phase ι d) : Prop :=
  ∀ a b : ℝ, a < b → (∀ t ∈ Icc a b, t ∈ window ∧ t ∈ (m.vf d).times z) →
    let B := tax * w ^ jointExp (Fintype.card ι) d
    ∃ t ∈ Icc a b, ∃ u, |w ^ 3 * (b - a) * u| ≤ 1 ∧
      ∀ k, let x := similarity w ((m.vf d).flow t z)
        secure m B (P k) x u ∧ secure m B (P k) (reversePhase x) u

-- Occupation area less than one (in scaled time) allows sampling.
theorem sample {window : Set ℝ} {z : Phase ι d} {T : Set (Phase ι d × ℝ)}
    {w : ℝ} (hw : 0 < w)
    (h : ofReal (w ^ 3) * volume (Prod.mk z ⁻¹' hits (m.vf d) window T) < 1)
    {a b : ℝ} (hab : a < b) (hv : ∀ t ∈ Icc a b, t ∈ window ∧ t ∈ (m.vf d).times z) :
    ∃ t ∈ Icc a b, ∃ u, |w ^ 3 * (b - a) * u| ≤ 1 ∧ ((m.vf d).flow t z, u) ∉ T := by
  have hw3 := pow_pos hw 3
  have hp := mul_pos hw3 (sub_pos.mpr hab)
  by_contra! full
  have inc : Icc a b ×ˢ Icc 0 (w ^ 3 * (b - a))⁻¹ ⊆ Prod.mk z ⁻¹' hits (m.vf d) window T := by
    rintro ⟨t, u⟩ ⟨ht, hu, hu'⟩
    refine ⟨⟨(hv t ht).2, (hv t ht).1⟩, full t ht u ?_⟩
    rw [abs_of_nonneg (mul_nonneg hp.le hu)]
    exact (mul_le_mul_of_nonneg_left hu' hp.le).trans_eq (mul_inv_cancel₀ hp.ne')
  refine h.not_ge (le_trans ?_ (mul_le_mul_right (measure_mono inc) _))
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
    ← mul_assoc, ← ENNReal.ofReal_mul hw3.le, ← ENNReal.ofReal_mul hp.le,
    mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one]

-- Put the pieces together. By Markov, low occupation of
-- the discarded region holds except on a set paid by the tax.
theorem estimate [Fintype κ] (hm : m.Pos) (e : ℝ) (j : Biv d)
    {window : Set ℝ} {S : Set (Phase ι d)} {D w : ℝ}
    (hv : MeasurableSet window) (hS : MeasurableSet S)
    (cap : VisitCap (m.vf d) window S D) (hw : 0 < w) (tax : ℝ)
    (P : κ → Probe (Phase ι d × ℝ)) :
    (m.vol (.joint e j)).restrict S {z | ¬ Solvent m window w tax P z} ≤
      ofReal D * ofReal (Fintype.card (Bool × κ)) * ofReal tax := by
  obtain ⟨T, hT, hc, hprice⟩ := discard_scale (tax := tax) m e j hw P
  let f z := ofReal (w ^ 3) * volume (Prod.mk z ⁻¹' hits (m.vf d) window T)
  have hf : Measurable f :=
    (measurable_measure_prodMk_left (measurableSet_hits _ hv hT.measurableSet)).const_mul _
  refine le_trans ?_ ((mul_meas_ge_le_lintegral
    (μ := (m.vol (.joint e j)).restrict S) hf 1).trans ?_)
  · rw [one_mul]
    refine measure_mono_ae (ae_restrict_of_ae ?_)
    refine (m.ae_mem_locus (.joint e j)).mono fun z hz h => show 1 ≤ f z from le_of_not_gt fun hsmall
      => h ?_
    obtain ⟨-, -, he, hj, -⟩ := m.mem_locus_joint.mp hz
    intro a b hab hv
    obtain ⟨t, ht, u, hu, hp⟩ := sample hw hsmall hab hv
    exact ⟨t, ht, u, hu, hprice _ hp ((m.H_flow t z).trans he) ((m.J_flow t z).trans hj)⟩
  · unfold f
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (lintegral_hits _ _ (hm.carries_flow _)
      hT.measurableSet hS hv cap) _).trans ?_
    rw [mul_left_comm, mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_right hc _

/-- Multiplier for finite-time cost bounds. -/
@[expose] public def factor (κ : Type) (T : ℝ) : ℝ := T * Nat.card (Bool × κ)

/-- On a fixed time window, failure of solvency has volume
charged directly to the tax. -/
public theorem cost [Finite κ] (hm : m.Pos) (e : ℝ) (j : Biv d)
    {T w : ℝ} (hT : 0 ≤ T) (hw : 0 < w) (tax : ℝ)
    (P : κ → Probe (Phase ι d × ℝ)) :
    m.vol (.joint e j) {z | ¬ Solvent m (Icc 0 T) w tax P z} ≤
      ofReal (factor κ T * tax) := by
  let := Fintype.ofFinite κ
  have cap : VisitCap (m.vf d) (Icc 0 T) univ T := fun _ =>
    calc _ ≤ volume (Icc 0 T) := measure_mono (fun _ hx => hx.1.2)
         _ = _ := by rw [Real.volume_Icc, sub_zero]
  rw [factor, Nat.card_eq_fintype_card,
    ENNReal.ofReal_mul (mul_nonneg hT (Nat.cast_nonneg _)), ENNReal.ofReal_mul hT,
    ← Measure.restrict_univ (μ := m.vol _)]
  exact estimate hm e j measurableSet_Icc .univ cap hw tax P

/-- For almost every anomalous seed, solvency holds eventually along
any fixed countable scheme with summable taxes. We express the
"eventually" using an arbitrary rank. -/
public theorem ae_solvent {τ : Type} [Countable τ] [Finite κ]
    (hm : m.Pos) (e : ℝ) (j : Biv d)
    {w tax : τ → ℝ} (hw : ∀ i, 0 < w i)
    (htax : ∀ i, 0 < tax i) (hs : Summable tax)
    (P : τ → κ → Probe (Phase ι d × ℝ)) (rank : τ → ℝ) :
    ∀ᵐ z ∂m.vol (.joint e j), m.Anomalous .future z →
      ∃ K, ∀ i, K ≤ rank i → Solvent m univ (w i) (tax i) (P i) z := by
  let := Fintype.ofFinite κ
  apply ae_escape
  intro S D hS hn
  have bound := ENNReal.tsum_le_tsum fun i =>
    estimate hm e j .univ hS hn (hw i) (tax i) (P i)
  rw [ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_tsum_of_nonneg (fun i => (htax i).le) hs] at bound
  have fin := bound.trans_lt (by finiteness)
  refine (ae_finite_setOfPred_mem fin.ne).mono fun z hz => ?_
  obtain ⟨b, hb⟩ := (hz.image rank).bddAbove
  refine ⟨b + 1, fun i hi => by_contra fun h => ?_⟩
  exact (lt_add_one b).not_ge (hi.trans (hb ⟨i, h, rfl⟩))

/-! ## Lifting from a regular fiber to a slab

Use the general lower bound for volumes of open targets cut out
by thin constraints (regular-fiber volume is lower semicontinuous).
Allow a fixed density factor, and convert from the given ambient
volume to the cloud normalization, ending up with a constant we
can absorb in the gauge. -/

theorem compact_slab {E B : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasureSpace B]
    [FiniteDimensional ℝ B] [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)]
    (f : E → B) {w : ℝ≥0∞} (hw : w ≠ 0) (hw' : w ≠ ∞) :
    ∃ c : ℝ, 0 < c ∧ ∀ {b : B} {s : Set E}, IsOpen s → ContinuousOn f s →
      ∀ {p cap : ℝ}, 0 ≤ p → ofReal p < w * fiberVol f b s → 0 < cap →
        ∃ ε, 0 < ε ∧ ε ≤ cap ∧ ∃ K : Set E, IsCompact K ∧
          c * (p * ε ^ Module.finrank ℝ B) ≤ Cloud.volR K ∧
          K ⊆ s ∩ f ⁻¹' Metric.ball b ε := by
  let c := (Measure.addHaar : Measure E).addHaarScalarFactor volume
  have hc : 0 < (c : ℝ) := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ..
  have he : (Measure.addHaar : Measure E) = c • volume := Measure.isAddLeftInvariant_eq_smul ..
  let v := volume (Metric.ball (0 : B) 1)
  have hv : 0 < v.toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨c * (v.toReal / w.toReal), mul_pos hc (div_pos hv (ENNReal.toReal_pos hw hw')), ?_⟩
  intro b s hs hf p cap hp hsize hcap
  rw [mul_comm w, ← ENNReal.div_lt_iff (.inl hw) (.inl hw')] at hsize
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ofReal p / w * volume (Metric.ball b ε) <
      volume (s ∩ f ⁻¹' Metric.ball b ε) :=
    (not_frequently.mp (fun h => hsize.not_ge (fiberVol_le_of_slab hs h))).mono
      fun _ h => lt_of_not_ge h
  obtain ⟨ε, hgt, hε, hcap'⟩ := (hev.and (Ioc_mem_nhdsGT hcap)).exists
  obtain ⟨K, hsub, hK, hlt⟩ :=
    (hf.isOpen_inter_preimage hs Metric.isOpen_ball).exists_lt_isCompact hgt
  refine ⟨ε, hε, hcap', K, hK, ?_, hsub⟩
  have hreal := ENNReal.toReal_mono hK.measure_lt_top.ne hlt.le
  rw [Measure.addHaar_ball_of_pos _ _ hε, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hp,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hε.le _)] at hreal
  rw [Cloud.volR, Cloud.vol_eq, he, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact Eq.trans_le
    (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm v.toReal, mul_assoc]) hreal

set_option synthInstance.maxSize 512

theorem jointArea_fiber (m : Mass ι) (e : ℝ) (j : Biv d)
    {T : Set (Phase ι d × ℝ)} (hT : IsOpen T) :
    jointArea m e j T =
      m.scaling d * fiberVol (fun z => m.trunk z.1) (0, e, j) (T ∩ (ordinary ×ˢ univ)) := by
  have h : m.vol (.joint e j) =
      m.scaling d • (fiberVol m.trunk (0, e, j)).restrict ordinary := rfl
  have : SigmaFinite (fiberVol m.trunk (0, e, j)) := fiberVol_sigmaFinite _ _
  rw [jointArea, h, Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hT.measurableSet, fiberVol_comp_fst]

theorem unpack {z : Phase ι d} {e ε : ℝ} {j : Biv d} (ht : m.total = 1)
    (h : m.trunk z ∈ Metric.ball (0, e, j) ε) :
    ‖m.cm z.1‖ ≤ ε ∧ ‖m.cm z.2‖ ≤ ε ∧ |m.H z - e| ≤ ε ∧ ‖m.J z - j‖ ≤ ε := by
  rw [Metric.mem_ball, Mass.trunk, Mass.com_apply, ht, Real.sqrt_one, one_smul, one_smul] at h
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq] at h
  have h' := h.le
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, dist_eq_norm,
    max_le_iff] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

theorem trunk_dim : Module.finrank ℝ (Trunk d) = 2 * d + 1 + bivDim d := by
  simp only [Trunk, V, Biv, Module.finrank_prod, finrank_euclideanSpace,
    Fintype.card_fin, Module.finrank_self, two_mul, Nat.add_assoc]

open Ul
open scoped Gauge

theorem rich [World]
    (hm : m.Pos) (ht : m.total = 1) {e B : Ul ℝ} {j : Ul (Biv d)}
    {T : Ul (Set (Phase ι d × ℝ))} (hT : std IsOpen T)
    (hB : 0 < B) (h : std ofReal B < std (jointArea m) e j T) :
    Rich m e j B T := by
  obtain ⟨c, hc, hl⟩ := compact_slab (fun x : Phase ι d × ℝ => m.trunk x.1)
    (hm.scaling_pos d).ne' (m.scaling_lt_top d).ne
  rw [trunk_dim] at hl
  intro cap hcap
  have lift : ∃ ε, 0 < ε ∧ ε ≤ cap ∧ ∃ K : Ul (Set (Phase ι d × ℝ)), std IsCompact K ∧
      std c * (B * ε ^ (2 * d + 1 + bivDim d)) ≤ std Cloud.volR K ∧
      ∀ x, x ∈ K → x ∈ T ∧ Slab m e j ε x.fst := by
    transfer [hT, hB, h, hcap]
    intro ho hp hv hcap
    rw [jointArea_fiber _ _ _ ho] at hv
    obtain ⟨ε, hε, hc, K, hK, hv, hsub⟩ :=
      hl (ho.inter (isOpen_ordinary.prod isOpen_univ))
        (fun x hx => ((m.contDiffAt_trunk (n := 1) hx.2.1).continuousAt.comp
          continuousAt_fst).continuousWithinAt) hp.le hv hcap
    exact ⟨ε, hε, hc, K, hK, hv, fun _ hx =>
      ⟨(hsub hx).1.1, (hsub hx).1.2.1, unpack ht (hsub hx).2⟩⟩
  obtain ⟨ε, hε, he, K, hK, hv, hsub⟩ := lift
  have he' := mul_pos hB (pow_pos hε (2 * d + 1 + bivDim d))
  have hc' : 0 < std c := by transfer; exact hc
  have hp := (mul_pos hc' he').trans_le hv
  refine ⟨ε, hε, he, ⟨K, hK, hp⟩, ?_, hsub⟩
  change _ ≼₀ std Cloud.volR K
  trop [hc', he', hv]

/-! ## Funding -/

variable [World]

theorem paid_of_secure (hm : m.Pos) (ht : m.total = 1)
    {B : Ul ℝ} {P} {z : Ul (Phase ι d)} {u}
    (hB : 0 < B) (h : std (secure m) B P z u) : Paid m B P z u := by
  intro r hx
  apply rich hm ht _ hB
  · transfer [h, hx]
    exact fun h hx => h _ hx
  · transfer; exact Probe.isOpen ..

/-- Solvency lifted, with the family given as separate probes
(more convenient for applications). -/
@[expose, ultra] public def USolvent (m : Mass ι) (window : Set ℝ) (w tax : Ul ℝ)
    (P : κ → Ul (Probe (Phase ι d × ℝ))) (z : Ul (Phase ι d)) : Prop :=
  ∃ Q : Ul (κ → Probe (Phase ι d × ℝ)), (∀ k, Q.at k = P k) ∧
    std (Solvent m window) w tax Q z

/-- The arc is part of this seed's motion during the window. -/
@[expose] public def Follows (window : Set ℝ) (z : Ul (Phase ι d)) (A : UArc m d) : Prop :=
  ∀ t ∈ A.I, t ∈ std window ∧ t ∈ m.utimes z ∧ A.z t = m.uflow t z

variable {window : Set ℝ} {z : Ul (Phase ι d)} {A : UArc m d}
  {w tax : Ul ℝ} {P : κ → Ul (Probe (Phase ι d × ℝ))}

/-- Find a paid sample (time interval given in physical units). -/
public theorem USolvent.sample (h : USolvent m window w tax P z)
    (hm : m.Pos) (ht : m.total = 1) (hw : 0 < w) (htax : 0 < tax)
    (follow : Follows window z A) {a b}
    (hab : a < b) (sub : Icc a b ⊆ A.I) :
    let B := tax * w ^ jointExp (Fintype.card ι) d
    ∃ t ∈ Icc a b, ∃ u, w ^ 3 * (b - a) * u ≼₀ 1 ∧
      ∀ k, Paid m B (P k) (usim w (A.z t)) u ∧
           Paid m B (P k) (urev (usim w (A.z t))) u := by
  obtain ⟨Q, hQ, h⟩ := h
  intro B
  have f := fun t (ht : t ∈ Icc a b) => follow t (sub ht)
  obtain ⟨t, ht', u, hu, hp⟩ : ∃ t ∈ Icc a b, ∃ u, |w ^ 3 * (b - a) * u| ≤ 1 ∧
      ∀ k, std (secure m) B (Q k) (usim w (A.z t)) u ∧
           std (secure m) B (Q k) (urev (usim w (A.z t))) u := by
    unfold B
    transfer [h, hab, f]
    intro h hab f
    obtain ⟨t, ht, u, hu, hp⟩ := h _ _ hab fun t ht => ⟨(f t ht).1, (f t ht).2.1⟩
    exact ⟨t, ht, u, hu, by rw [(f t ht).2.2]; exact hp⟩
  have hB : 0 < B := mul_pos htax (zpow_pos hw _)
  refine ⟨t, ht', u, by trop [hu], fun k => ?_⟩
  rw [← hQ k]
  exact ⟨paid_of_secure hm ht hB (hp _).1, paid_of_secure hm ht hB (hp _).2⟩

/-- At unit scale. -/
public theorem USolvent.funded (h : USolvent m window 1 tax P z)
    (hm : m.Pos) (ht : m.total = 1) (htax : 0 < tax)
    (follow : Follows window z A) :
    Funded tax P A := by
  intro a b hab sub
  obtain ⟨t, ht, u, hu, hp⟩ := h.sample hm ht zero_lt_one htax follow hab sub
  rw [one_zpow, mul_one, usim_one] at hp
  rw [one_pow, one_mul] at hu
  exact ⟨t, ht, u, hu, fun k => (hp k).1⟩

theorem funded_both {B : Ul ℝ}
    (h : ∀ a b, a < b → Icc a b ⊆ A.I →
      ∃ t ∈ Icc a b, ∃ u, (b - a) * u ≼₀ 1 ∧
        ∀ k, Paid m B (P k) (A.z t) u ∧ Paid m B (P k) (urev (A.z t)) u) :
    Funded B P A ∧ Funded B P A.reverse := by
  constructor <;> intro a b hab sub
  · obtain ⟨t, ht, u, hu, hp⟩ := h _ _ hab sub
    exact ⟨t, ht, u, hu, fun k => (hp k).1⟩
  · have neg : ∀ t ∈ Icc (-b) (-a), -t ∈ Icc a b := fun _ ht =>
      ⟨le_neg.mpr ht.2, neg_le.mpr ht.1⟩
    have sub' : Icc (-b) (-a) ⊆ A.I := fun t ht => by
      have h := sub (neg t ht)
      rwa [UArc.mem_reverse, neg_neg] at h
    obtain ⟨t, ht, u, hu, hp⟩ := h _ _ (neg_lt_neg hab) sub'
    rw [neg_sub_neg] at hu
    refine ⟨-t, neg t ht, u, hu, fun k => ?_⟩
    rw [UArc.reverse_z, neg_neg]
    exact (hp k).2

/-- Funding in both orientations after scaling, with tax
translated to scaled flux units. -/
public theorem USolvent.scale (h : USolvent m window w tax P z)
    (hm : m.Pos) (ht : m.total = 1) (hw : 0 < w) (htax : 0 < tax)
    (follow : Follows window z A) :
    let B := tax * w ^ jointExp (Fintype.card ι) d
    Funded B P (A.scale hw) ∧ Funded B P (A.scale hw).reverse := by
  apply funded_both
  intro a b hab sub
  have pos := pow_pos hw 3
  have mem : ∀ t ∈ Icc (a / w^3) (b / w^3), t * w^3 ∈ Icc a b := fun _ hx =>
    ⟨(div_le_iff₀ pos).mp hx.1, (le_div_iff₀ pos).mp hx.2⟩
  have sub' : Icc (a / w^3) (b / w^3) ⊆ A.I := fun t ht => by
    have h := sub (mem t ht)
    rwa [UArc.mem_scale, mul_div_cancel_right₀ _ pos.ne'] at h
  obtain ⟨t, ht, u, hu, hp⟩ :=
    h.sample hm ht hw htax follow ((div_lt_div_iff_of_pos_right pos).mpr hab) sub'
  rw [← sub_div, mul_div_cancel₀ _ pos.ne'] at hu
  refine ⟨_, mem t ht, u, hu, ?_⟩
  rw [UArc.scale_z, mul_div_cancel_right₀ _ pos.ne']
  exact hp

end Occupation
end OAI.MathematicalPhysics.NewtonianGravity.One
