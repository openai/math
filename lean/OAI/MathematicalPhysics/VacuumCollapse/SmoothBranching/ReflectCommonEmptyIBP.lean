module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFrameIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stokes on the cylinder and half-cylinder

For C¹ functions on the closed hemisphere (ambient values and derivatives)
the integral of `Qderiv i` is the boundary integral weighted by the normal
component. Deduce spacetime divergence identities on compact slabs.

We use the full-sphere result with a test approximating the characteristic
function. The boundary term is identified using latitude coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section
noncomputable section

namespace ADS
open Set Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace S3

lemma latitude_zero (u : S2) : latitude u 0 = equator u := by
  apply Subtype.ext
  rw [latitude, Real.arccos_zero, val_polar, Real.sin_pi_div_two, Real.cos_pi_div_two, one_smul]
  rfl

lemma continuous_z : Continuous z := (cm_z (k := 0)).continuous

lemma compact_hemi : IsCompact {q | 0 ≤ z q} :=
  (isClosed_le continuous_const continuous_z).isCompact

lemma ae_z_ne_zero : ∀ᵐ q ∂area3, z q ≠ 0 :=
  ae_iff.mpr (by simp only [not_not]; exact SlabLaw.area_wall)

lemma ae_half_pos : ∀ᵐ q ∂area3.restrict {q | 0 ≤ z q}, 0 < z q :=
  ((ae_restrict_mem measurableSet_hemi).and (ae_restrict_of_ae ae_z_ne_zero)).mono
    fun _ h => lt_of_le_of_ne h.1 (Ne.symm h.2)

lemma area_split :
    area3 = area3.restrict {q | 0 ≤ z q} + area3.restrict {q | z q ≤ 0} := by
  have h : area3.restrict {q | z q ≤ 0} = area3.restrict ({q | 0 ≤ z q}ᶜ) :=
    Measure.restrict_congr_set (ae_z_ne_zero.mono fun q h => propext
      ⟨fun hx => not_le.mpr (lt_of_le_of_ne hx h), fun (hx : ¬ 0 ≤ z q) => (not_le.mp hx).le⟩)
  rw [h, Measure.restrict_add_restrict_compl measurableSet_hemi]

lemma half_mp_neg :
    MeasurePreserving (fun q : S3 => -q)
      (area3.restrict {q | 0 ≤ z q}) (area3.restrict {q | z q ≤ 0}) := by
  have m : MeasurableSet {q | z q ≤ 0} := continuous_z.measurable measurableSet_Iic
  convert area_mp_neg.restrict_preimage m using 2
  ext q
  change 0 ≤ z q ↔ -z q ≤ 0
  exact neg_nonpos.symm

lemma half_mp_inv :
    MeasurePreserving (fun q : S3 => q⁻¹)
      (area3.restrict {q | 0 ≤ z q}) (area3.restrict {q | 0 ≤ z q}) := by
  convert area_mp_inv.restrict_preimage measurableSet_hemi using 2
  ext q
  change (0 ≤ z q) ↔ (0 ≤ z q⁻¹)
  rw [z_inv]

lemma half_mp_mirror :
    MeasurePreserving mirror
      (area3.restrict {q | 0 ≤ z q}) (area3.restrict {q | z q ≤ 0}) :=
  half_mp_neg.comp half_mp_inv

lemma embedding_neg : MeasurableEmbedding (fun q : S3 => -q) :=
  half_mp_neg.measurable.measurableEmbedding
    (Function.LeftInverse.injective (g := Neg.neg)
      (fun _ => Subtype.ext (neg_neg _)))

lemma integral_split_neg {f : S3 → E} (hf : Integrable f area3) :
    ∫ q, f q ∂area3 =
      (∫ q in {q | 0 ≤ z q}, f q ∂area3) +
        ∫ q in {q | 0 ≤ z q}, f (-q) ∂area3 := by
  conv_lhs => rw [area_split]
  rw [integral_add_measure hf.restrict hf.restrict, half_mp_neg.integral_comp embedding_neg f]

end S3

open S3
local notation "H" => Set.ofPred (fun q => 0 ≤ z q)

private def cut (ε t : ℝ) := Real.smoothTransition (t/ε)

private lemma cd_cut (ε : ℝ) : ContDiff ℝ 1 (cut ε) :=
  (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_id.div_const ε)

private lemma continuous_deriv_cut (ε : ℝ) : Continuous (deriv (cut ε)) :=
  (cd_cut ε).continuous_deriv le_rfl

private lemma cut_one {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) : cut ε t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr ht)

private lemma tends_peak [CompleteSpace E] {g : ℝ → E} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun ε => ∫ t in Icc (0 : ℝ) 1, deriv (cut ε) t • g t)
      (𝓝[>] 0) (𝓝 (g 0)) := by
  refine tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto measurableSet_Icc
    measurableSet_Icc subset_rfl self_mem_nhdsWithin
    isCompact_Icc.measure_ne_top ?_ ?_ ?_
    (.of_forall (fun ε => (continuous_deriv_cut ε).aestronglyMeasurable))
    (hg.integrableOn_compact isCompact_Icc) (hg 0 ⟨le_rfl, zero_le_one⟩)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) t _
    exact Monotone.deriv_nonneg fun _ _ h =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right h hε.le)
  · intro u hu hu₀
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hu₀)
    refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε t ht
    have h : r ≤ t :=
      le_of_not_gt fun h => ht.2 (hr' (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg ht.1.1]))
    have he : cut ε =ᶠ[𝓝 t] fun _ => 1 :=
      (eventually_ge_nhds (hε.2.trans_le h)).mono fun _ hx => cut_one hε.1 hx
    rwa [he.deriv_eq, deriv_const, Pi.zero_apply, dist_self]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    have hc : cut ε 0 = 0 := by simp [cut]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_deriv_eq_sub _ ((continuous_deriv_cut ε).intervalIntegrable _ _),
      hc, cut_one hε.1 hε.2, sub_zero]
    exact fun x _ => (cd_cut ε).differentiable one_ne_zero x

private lemma tends_boundary [CompleteSpace E] {f : S3 → E} (hf : ContinuousOn f H) :
    Tendsto (fun ε => ∫ q in H, deriv (cut ε) (z q) • f q ∂area3)
      (𝓝[>] 0) (𝓝 (∫ u, f (equator u) ∂area2)) := by
  let g := fun t => √(1-t^2) • ∫ u, f (latitude u t) ∂area2
  have hz {t} (ht : t ∈ Icc (0 : ℝ) 1) (u : S2) : z (latitude u t) = t :=
    z_latitude u ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1, ht.2⟩
  have hg : ContinuousOn g (Icc 0 1) := by
    refine ContinuousOn.smul (by fun_prop) (continuousOn_integral_of_compact_support
      isCompact_univ (hf.comp continuous_latitude.continuousOn ?_) (fun _ _ _ h => (h trivial).elim))
    intro p hp
    change 0 ≤ z (latitude p.2 p.1)
    exact hp.1.1.trans_eq (hz hp.1 _).symm
  have g0 : g 0 = ∫ u, f (equator u) ∂area2 := by simp [g, latitude_zero]
  rw [← g0]
  refine (tends_peak hg).congr (fun ε => ?_)
  rw [integral_latitude_half (f := fun q => deriv (cut ε) (z q) • f q)
      ((((continuous_deriv_cut ε).comp continuous_z).continuousOn.smul hf).integrableOn_compact
        compact_hemi), intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
  simp only [g, hz ht, integral_smul]
  exact smul_comm ..

private lemma tends_bulk {f : S3 → E} (hf : ContinuousOn f H) :
    Tendsto (fun ε => ∫ q in H, cut ε (z q) • f q ∂area3)
      (𝓝[>] 0) (𝓝 (∫ q in H, f q ∂area3)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖f q‖)
    (.of_forall fun ε => ((((cd_cut ε).continuous.comp continuous_z).continuousOn.smul hf)
      |>.integrableOn_compact compact_hemi).aestronglyMeasurable)
    (.of_forall fun ε => .of_forall fun q => ?_) (hf.integrableOn_compact compact_hemi).norm
    (ae_half_pos.mono fun q h => tendsto_const_nhds.congr' ?_)
  · rw [norm_smul, cut, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · filter_upwards [Ioc_mem_nhdsGT h] with ε hε
    rw [cut_one hε.1 hε.2, one_smul]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.continuousAt_frD {m n : ℕ} {M : Mfd m}
    {fr : M → Mat m n} {co : M → Mat n m} {f : M → E} {x : M}
    (hf : CmAt M 1 f x) (hf' : IsDFrame M fr co) (i : Fin n) :
    ContinuousAt (frD M fr i f) x :=
  (hf.frD hf' i (r := 0) (by simp)).continuousAt

lemma integral_Qderiv_half {f : S3 → E} (hf : ∀ q, 0 ≤ z q → CmAt S3 1 f q) (i : Fin 3) :
    ∫ q in H, Qderiv i f q ∂area3 = ∫ u, u.val i • f (equator u) ∂area2 := by
  by_cases h : CompleteSpace E
  swap
  · rw [integral, integral, dite_eq_right h, dite_eq_right h]
  have cf : ContinuousOn f H :=
    fun q hq => (hf q hq).continuousAt.continuousWithinAt
  have cd : ContinuousOn (Qderiv i f) H :=
    fun q hq => ((hf q hq).continuousAt_frD isDFrame i).continuousWithinAt
  have cg : ContinuousOn (fun q => xyz q i • f q) H :=
    (((continuous_apply i).comp (cm_xyz (k := 0)).continuous).continuousOn.smul cf)
  have tend := tends_boundary cg
  simp only [xyz_equator] at tend
  refine tendsto_nhds_unique_of_eventuallyEq (tends_bulk cd) tend ?_
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  let φ := cut ε
  let g := fun q => φ (z q) • f q
  have ge (q) (hq : q ∉ H) : g =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [continuous_z.continuousAt.eventually (gt_mem_nhds (not_le.mp hq))]
      with p hp
    change φ (z p) • f p = 0
    exact (show φ (z p) = 0 from Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hp.le he.le)) ▸ zero_smul ℝ (f p)
  have cc (q : S3) : CmAt S3 1 (fun q => φ (z q)) q :=
    (cm_z q).postcomp (cd_cut ε).contDiffAt
  have hg : Cm S3 1 g := by
    intro q
    by_cases hq : q ∈ H
    · exact (cc q).smul (hf q hq)
    · exact cmAt_const.congr_of_eventuallyEq (ge q hq)
  have hder (q) (hq : q ∈ H) :
      cut ε (z q) • Qderiv i f q - deriv (cut ε) (z q) • (xyz q i • f q) = Qderiv i g q := by
    have hd : Qderiv i (fun q => φ (z q)) q = -(xyz q i * deriv φ (z q)) := by
      have dz := Qderiv_z i q
      unfold Qderiv at dz ⊢
      rw [frD_postcomp frame (cm_z q) ((cd_cut ε).differentiable one_ne_zero _),
        fderiv_eq_smul_deriv, dz, smul_eq_mul, neg_mul]
    unfold g
    unfold Qderiv at hd ⊢
    rw [frD_smul frame (cc q) (hf q hq), hd, neg_smul, mul_comm (xyz q i),
      mul_smul, sub_eq_add_neg, add_comm]
  apply sub_eq_zero.mp
  rw [← integral_sub, setIntegral_congr_fun measurableSet_hemi hder,
    setIntegral_eq_integral_of_forall_compl_eq_zero, integral_Qderiv_eq_zero hg]
  · exact fun q hq => (frD_congr frame i (ge q hq)).trans (frD_const ..)
  · exact ((((cd_cut ε).continuous.comp continuous_z).continuousOn.smul cd)
      |>.integrableOn_compact compact_hemi)
  · exact ((((continuous_deriv_cut ε).comp continuous_z).continuousOn.smul cg)
      |>.integrableOn_compact compact_hemi)

/-- Spatial divergence version. -/
lemma integral_Qdiv_half {f : Fin 3 → S3 → E}
    (hf : ∀ i q, 0 ≤ z q → CmAt S3 1 (f i) q) :
    ∫ q in H, ∑ i, Qderiv i (f i) q ∂area3 =
    ∫ u, ∑ i, u.val i • f i (equator u) ∂area2 := by
  have cg (i) : ContinuousOn (Qderiv i (f i)) H :=
    fun q hq => ((hf i q hq).continuousAt_frD isDFrame i).continuousWithinAt
  have cf (i) : Continuous (fun u => f i (equator u)) :=
    continuous_iff_continuousAt.mpr fun u =>
      (hf i (equator u) (z_equator u).ge).continuousAt.comp
        (cd_equator (k := 0)).continuous.continuousAt
  rw [integral_finsetSum _ fun i _ => (cg i).integrableOn_compact compact_hemi,
    integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_Qderiv_half (hf i) i
  · intro i _
    exact (((continuous_apply i).comp continuous_subtype_val).smul (cf i))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### Spacetime -/

namespace SlabLaw

lemma slab_prod_space (I : Set ℝ) : Slab I = I ×ˢ univ := by
  ext
  exact (and_iff_left trivial).symm

lemma slabVol_eq_prod (I : Set ℝ) :
    slabVol I = (volume.restrict I).prod area3 := by
  simpa only [slabVol, slab_prod_space, Measure.restrict_univ] using
    (Measure.prod_restrict (μ := volume) (ν := area3) I univ).symm

lemma iSlabVol_eq_prod (I : Set ℝ) :
    iSlabVol I = (volume.restrict I).prod (area3.restrict H) :=
  (Measure.prod_restrict I H).symm

end SlabLaw

open SlabLaw
variable {a b : ℝ} {f : ESU → E}

lemma integrableOn_Ederiv {s : Set ESU} (hs : IsCompact s) (hf : ∀ p ∈ s, CmAt ESU 1 f p)
    (i : Fin 4) : IntegrableOn (Ederiv i f) s volESU :=
  ContinuousOn.integrableOn_compact hs
    (fun p hp => ((hf p hp).continuousAt_frD ESU.isDFrame i).continuousWithinAt)

lemma integral_Ederiv_time (hab : a ≤ b) {s : Set S3} (hs : IsCompact s)
    (hf : ∀ p ∈ Icc a b ×ˢ s, CmAt ESU 1 f p) :
    ∫ p in Icc a b ×ˢ s, Ederiv 0 f p ∂volESU =
      (∫ q in s, f (b,q) ∂area3) - ∫ q in s, f (a,q) ∂area3 := by
  by_cases h : CompleteSpace E
  swap
  · simp only [integral, dite_eq_right h, sub_self]
  have eq : volESU.restrict (Icc a b ×ˢ s) =
      (volume.restrict (Icc a b)).prod (area3.restrict s) :=
    (Measure.prod_restrict ..).symm
  have fi (t) (ht : t ∈ Icc a b) : IntegrableOn (fun q => f (t,q)) s area3 :=
    ContinuousOn.integrableOn_compact hs (fun q hq =>
      ((hf (t,q) ⟨ht,hq⟩).slice_right reg).continuousAt.continuousWithinAt)
  rw [eq, integral_prod_symm,
      ← integral_sub (fi b ⟨hab,le_rfl⟩) (fi a ⟨le_rfl,hab⟩)]
  · refine setIntegral_congr_fun hs.measurableSet (fun q hq => ?_)
    have hc : ContinuousOn (fun t => Ederiv 0 f (t,q)) (Icc a b) :=
      fun t ht => (((hf (t,q) ⟨ht,hq⟩).continuousAt_frD ESU.isDFrame 0).comp (f := fun t => (t,q))
        (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => f (t,q)) (fun t ht => hasDerivAt_Ederiv (hf _ ⟨?_, hq⟩))
      (hc.intervalIntegrable_of_Icc hab)
    rwa [uIcc_of_le hab] at ht
  · rw [← eq]
    exact integrableOn_Ederiv (isCompact_Icc.prod hs) hf _

lemma integral_Ederiv_time_iSlab (hab : a ≤ b)
    (hf : ∀ p ∈ iSlab (Icc a b), CmAt ESU 1 f p) :
    ∫ p, Ederiv 0 f p ∂iSlabVol (Icc a b) =
      (∫ q in H, f (b,q) ∂area3) - ∫ q in H, f (a,q) ∂area3 :=
  integral_Ederiv_time hab compact_hemi hf

lemma integral_Ederiv_time_slab (hab : a ≤ b)
    (hf : ∀ p ∈ Slab (Icc a b), CmAt ESU 1 f p) :
    ∫ p, Ederiv 0 f p ∂slabVol (Icc a b) =
      (∫ q, f (b,q) ∂area3) - ∫ q, f (a,q) ∂area3 := by
  rw [slab_prod_space] at hf
  rw [slabVol, slab_prod_space, integral_Ederiv_time hab isCompact_univ hf, Measure.restrict_univ]

lemma integral_Ederiv_space_slab {I : Set ℝ} (hI : IsCompact I)
    (hf : ∀ p ∈ Slab I, CmAt ESU 1 f p) (i : Fin 3) :
    ∫ p, Ederiv i.succ f p ∂slabVol I = 0 := by
  rw [slabVol_eq_prod, integral_prod]
  · refine setIntegral_eq_zero_of_forall_eq_zero ?_
    intro t ht
    have eq (q) : Ederiv i.succ f (t,q) = Qderiv i (fun q => f (t,q)) q :=
      Ederiv_space (hf (t,q) ht) i
    simp_rw [eq]
    exact integral_Qderiv_eq_zero (fun q => (hf (t,q) ht).slice_right reg) i
  · rw [← slabVol_eq_prod]
    exact integrableOn_Ederiv (compact_slab hI) hf _

lemma integral_Ederiv_iSlab {I : Set ℝ} (hI : IsCompact I)
    (hf : ∀ p ∈ iSlab I, CmAt ESU 1 f p) (i : Fin 3) :
    ∫ p, Ederiv i.succ f p ∂iSlabVol I =
      ∫ t in I, ∫ u, u.val i • f (t,equator u) ∂area2 := by
  rw [iSlabVol_eq_prod, integral_prod]
  · refine setIntegral_congr_fun hI.measurableSet (fun t ht => ?_)
    refine Eq.trans ?_ (integral_Qderiv_half (f := fun q => f (t,q))
      (fun q hq => (hf (t,q) ⟨ht,hq⟩).slice_right reg) i)
    exact setIntegral_congr_fun measurableSet_hemi
      (fun q hq => Ederiv_space (hf (t,q) ⟨ht,hq⟩) i)
  · rw [← iSlabVol_eq_prod]
    exact integrableOn_Ederiv (compact_half hI) hf _

lemma integral_Ediv_slab {f : Fin 4 → ESU → E} (hab : a ≤ b)
    (hf : ∀ i, ∀ p ∈ Slab (Icc a b), CmAt ESU 1 (f i) p) :
    ∫ p, ∑ i, Ederiv i (f i) p ∂slabVol (Icc a b) =
      (∫ q, f 0 (b,q) ∂area3) - ∫ q, f 0 (a,q) ∂area3 := by
  rw [integral_finsetSum, Fin.sum_univ_succ, integral_Ederiv_time_slab hab (hf _),
    Finset.sum_eq_zero, add_zero]
  · exact fun i _ => integral_Ederiv_space_slab isCompact_Icc (hf _) i
  · exact fun i _ => integrableOn_Ederiv (compact_slab isCompact_Icc) (hf i) i

lemma integral_Ediv_iSlab {f : Fin 4 → ESU → E} (hab : a ≤ b)
    (hf : ∀ i, ∀ p ∈ iSlab (Icc a b), CmAt ESU 1 (f i) p) :
    ∫ p, ∑ i, Ederiv i (f i) p ∂iSlabVol (Icc a b) =
      (∫ q in H, f 0 (b,q) ∂area3) - (∫ q in H, f 0 (a,q) ∂area3) +
      ∫ t in a..b, ∫ u, ∑ i, u.val i • f i.succ (t,equator u) ∂area2 := by
  have fi (i) : Integrable (Ederiv i (f i)) (iSlabVol (Icc a b)) :=
    integrableOn_Ederiv (compact_half isCompact_Icc) (hf i) i
  simp_rw [Fin.sum_univ_succ (n := 3)]
  have gi : Integrable (fun p => ∑ i : Fin 3, Ederiv i.succ (f i.succ) p)
      (iSlabVol (Icc a b)) :=
    integrable_finsetSum _ fun _ _ => fi _
  rw [integral_add (fi 0) gi, integral_Ederiv_time_iSlab hab (hf _),
    iSlabVol_eq_prod, integral_prod, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  · congr 1
    refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    refine Eq.trans ?_ (integral_Qdiv_half (f := fun i q => f i.succ (t,q))
      (fun i q hq => (hf _ (t,q) ⟨ht,hq⟩).slice_right reg))
    exact setIntegral_congr_fun measurableSet_hemi
      (fun q hq => Finset.sum_congr rfl fun i _ => Ederiv_space (hf _ (t,q) ⟨ht,hq⟩) i)
  · rwa [← iSlabVol_eq_prod]

end ADS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
