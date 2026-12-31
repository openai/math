module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyHalf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.HomWrap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonRMicroCapsLocalPW
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyIBP
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two faces

Piecewise calculus on slab halves; frame divergence through the wall from
Stokes; periodic extension with norm control; estimates via spectral
weights (Sobolev embedding and interpolating the purely temporal norm with
the full norm).
Gagliardo–Nirenberg on periodic extension; tame product estimate.
Completes `LocalPWAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix
open Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped FastInstances.Normed
open Filter MeasureTheory

open Set Matrix
open scoped Topology

namespace Local

open SlabLaw

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {I : Set ℝ} {x y : ℝ} {p : ESU}

section

variable {f a b : ESU → E}

lemma twin_of (h : Cm ESU ∞ f) : Twin I f f f :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Eventually.of_forall h, fun _ _ => Eventually.of_forall h⟩

lemma twin_comp (h : Twin I f a b) {P : E → F} (hp : ContDiff ℝ ∞ P) :
    Twin I (P ∘ f) (P ∘ a) (P ∘ b) where
  plus _ hx := congrArg P (h.plus hx)
  minus _ hx := congrArg P (h.minus hx)
  plus_smooth _ hx := (h.plus_smooth _ hx).mono fun _ he => he.postcomp hp.contDiffAt
  minus_smooth _ hx := (h.minus_smooth _ hx).mono fun _ he => he.postcomp hp.contDiffAt

lemma twin_prod {g c d : ESU → F} (h : Twin I f a b) (h' : Twin I g c d) :
    Twin I (fun p => (f p,g p)) (fun p => (a p,c p)) (fun p => (b p,d p)) where
  plus _ hx := Prod.ext (h.plus hx) (h'.plus hx)
  minus _ hx := Prod.ext (h.minus hx) (h'.minus hx)
  plus_smooth _ hx := ((h.plus_smooth _ hx).and (h'.plus_smooth _ hx)).mono
    fun _ he => he.1.prodMk he.2
  minus_smooth _ hx := ((h.minus_smooth _ hx).and (h'.minus_smooth _ hx)).mono
    fun _ he => he.1.prodMk he.2

lemma twin_add {g c d : ESU → E} (h : Twin I f a b) (h' : Twin I g c d) :
    Twin I (f+g) (a+c) (b+d) :=
  twin_comp (twin_prod h h') (contDiff_fst.add contDiff_snd)

lemma twin_pi {ι : Type} [Fintype ι] {f a b : ESU → ι → E}
    (h : ∀ i, Twin I (fun p => f p i) (fun p => a p i) (fun p => b p i)) :
    Twin I f a b where
  plus _ hx := funext fun i => (h i).plus hx
  minus _ hx := funext fun i => (h i).minus hx
  plus_smooth _ hx := by
    simp only [cmAt_pi, eventually_all]
    exact fun i => (h i).plus_smooth _ hx
  minus_smooth _ hx := by
    simp only [cmAt_pi, eventually_all]
    exact fun i => (h i).minus_smooth _ hx

lemma north (h : Twin I f a b) (ht : p.1 ∈ interior I) (hs : 0 < ESU.z p) :
    f =ᶠ[𝓝 p] a := by
  filter_upwards [continuous_fst.continuousAt (mem_interior_iff_mem_nhds.mp ht),
    continuous_z.continuousAt (Ioi_mem_nhds hs)] with q ht' hs'
  exact h.plus ⟨ht',hs'⟩

lemma south (h : Twin I f a b) (ht : p.1 ∈ interior I) (hs : ESU.z p < 0) :
    f =ᶠ[𝓝 p] b := by
  filter_upwards [continuous_fst.continuousAt (mem_interior_iff_mem_nhds.mp ht),
    continuous_z.continuousAt (Iio_mem_nhds hs)] with q ht' hs'
  exact h.minus ⟨ht',hs'⟩

lemma pw_cmAt (h : PW I f) (hp : p ∈ splitSlab (interior I)) : CmAt ESU ∞ f p := by
  obtain ⟨a,b,h⟩ := h
  have ht : p.1 ∈ I := interior_subset hp.1
  rcases lt_or_gt_of_ne hp.2 with hs|hs
  · exact (h.minus_cm _ ⟨ht,hs.le⟩).congr_of_eventuallyEq (south h hp.1 hs)
  · exact (h.plus_cm _ ⟨ht,hs.le⟩).congr_of_eventuallyEq (north h hp.1 hs)

lemma twin_diff (h : Twin I f a b) (hI : IsOpen I) (w : List (Fin 4)) :
    Twin I (Ederivs w f) (Ederivs w a) (Ederivs w b) where
  plus _ hp := frDs_congr _ _ (north h (by rw [hI.interior_eq]; exact hp.1) hp.2)
  minus _ hp := frDs_congr _ _ (south h (by rw [hI.interior_eq]; exact hp.1) hp.2)
  plus_smooth _ hx := (h.plus_smooth _ hx).mono fun _ he => he.Ederivs w
  minus_smooth _ hx := (h.minus_smooth _ hx).mono fun _ he => he.Ederivs w

lemma compact_d (h : IsCompact I) : IsCompact (iSlabD I) :=
  (compact_slab h).inter_right (isClosed_le continuous_z continuous_const)

lemma fin_vol {s : Set ESU} (h : IsCompact s) : IsFiniteMeasure (volESU.restrict s) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact h.measure_lt_top⟩

lemma cellVol_closed [Period] (s : ℝ) :
    cellVol s = slabVol (Icc s (s + Period.len)) := by
  unfold cellVol
  rw [slabVol_eq_prod, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← slabVol_eq_prod, ← slab_prod_space]
  rfl

lemma cylVol_closed [Period] : cylVol = slabVol (Icc 0 Period.len) := by
  rw [← cellVol_zero, cellVol_closed, zero_add]

lemma ae_day : ∀ᵐ p ∂slabVol (Icc x y), p.1 ∈ interior (Icc x y) := by
  rw [interior_Icc, slabVol_eq_prod, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ← slabVol_eq_prod]
  exact ae_restrict_mem (ms_slab measurableSet_Ioo)

lemma ae_north (h : Twin (Icc x y) f a b) :
    ∀ᵐ p ∂iSlabVol (Icc x y), f =ᶠ[𝓝 p] a := by
  have ht := ae_day (x := x) (y := y)
  rw [SlabLaw.split measurableSet_Icc, ae_add_measure_iff] at ht
  exact (ht.1.and (ae_pos measurableSet_Icc)).mono fun _ hp => north h hp.1 hp.2

lemma ae_south (h : Twin (Icc x y) f a b) :
    ∀ᵐ p ∂volESU.restrict (iSlabD (Icc x y)), f =ᶠ[𝓝 p] b := by
  have ht := ae_day (x := x) (y := y)
  rw [SlabLaw.split measurableSet_Icc, ae_add_measure_iff] at ht
  exact (ht.2.and (ae_neg measurableSet_Icc)).mono fun _ hp => south h hp.1 hp.2

lemma north_good (h : Twin (Icc x y) f a b) (k : ℕ) : DGood k (iSlabVol (Icc x y)) f :=
  (DGood.of_iSlab isCompact_Icc fun p hp => (h.plus_cm p hp).order k).congr (ae_north h)

lemma south_good (h : Twin (Icc x y) f a b) (k : ℕ) :
    DGood k (volESU.restrict (iSlabD (Icc x y))) f :=
  (DGood.of_compact (compact_d isCompact_Icc)
    fun p hp => (h.minus_cm p hp).order k).congr (ae_south h)

lemma pw_good (h : PW (Icc x y) f) (k : ℕ) : DGood k (slabVol (Icc x y)) f := by
  obtain ⟨_,_,h⟩ := h
  rw [SlabLaw.split measurableSet_Icc]
  exact (north_good h k).add_measure (south_good h k)

lemma pw_lp (h : PW (Icc x y) f) (w : List (Fin 4)) {q : ENNReal} :
    MemLp (Ederivs w f) q (slabVol (Icc x y)) := by
  have := show IsFiniteMeasure (slabVol (Icc x y)) from fin_vol (compact_slab isCompact_Icc)
  have hm := ((pw_good h w.length).fits w le_rfl).aestronglyMeasurable
  obtain ⟨a,b,h⟩ := h
  obtain ⟨A,ha⟩ := (compact_half isCompact_Icc).exists_bound_of_continuousOn fun p hp =>
    ((h.plus_cm p hp).Ederivs w).continuousAt.continuousWithinAt
  obtain ⟨B,hb⟩ := (compact_d isCompact_Icc).exists_bound_of_continuousOn fun p hp =>
    ((h.minus_cm p hp).Ederivs w).continuousAt.continuousWithinAt
  apply MemLp.of_bound hm (max A B)
  rw [SlabLaw.split measurableSet_Icc, ae_add_measure_iff]
  constructor
  · filter_upwards [ae_north h, ae_restrict_mem (ms_half measurableSet_Icc)] with p he hp
    unfold Ederivs
    rw [frDs_congr _ _ he]
    exact le_max_of_le_left (ha p hp)
  · filter_upwards [ae_south h, ae_restrict_mem (ms_d measurableSet_Icc)] with p he hp
    unfold Ederivs
    rw [frDs_congr _ _ he]
    exact le_max_of_le_right (hb p hp)

end

lemma twinCore : LocalTwinCoreAPI where
  of_cm := twin_of
  const _ := twin_of cm_const
  zero := twin_of cm_const
  neg h := twin_comp h contDiff_id.neg
  add := twin_add
  sub h h' := twin_comp (twin_prod h h') (contDiff_fst.sub contDiff_snd)
  prodMk := twin_prod
  comp := twin_comp
  sum {_ _ _ _ _ s} {_ _ _} h := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact twin_of cm_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact twin_add (h _ (Finset.mem_insert_self ..))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
  pi := twin_pi
  ed h hI i := twin_diff h hI [i]
  eds := twin_diff
  eds_plus h _ _ hp := frDs_congr _ _ (north h hp.1 hp.2)
  eds_minus h _ _ hp := frDs_congr _ _ (south h hp.1 hp.2)
  dNorm_plus h _ := dNorm_congr (ae_north h)
  dNorm_split h k := by
    dsimp only
    have hg := pw_good h.pw k
    rw [← dNorm_congr (ae_north h), ← dNorm_congr (ae_south h)]
    rw [SlabLaw.split measurableSet_Icc] at hg ⊢
    exact ⟨(north_good h k).dNorm_add_measure (south_good h k),
      hg.dNorm_mono_measure (le_add_of_nonneg_right bot_le),
      hg.dNorm_mono_measure (le_add_of_nonneg_left bot_le)⟩

attribute [local instance] twinCore

lemma pwCore : LocalPWCoreAPI where
  of_cm h := (twin_of h).pw
  const v := (Twin.const v).pw
  zero := Twin.zero.pw
  neg hf := by revert hf; rintro ⟨_,_,h⟩; exact h.neg.pw
  add hf := by revert hf; rintro ⟨_,_,h⟩ ⟨_,_,h'⟩; exact (h.add h').pw
  sub hf := by revert hf; rintro ⟨_,_,h⟩ ⟨_,_,h'⟩; exact (h.sub h').pw
  prodMk hf := by revert hf; rintro ⟨_,_,h⟩ ⟨_,_,h'⟩; exact (h.prodMk h').pw
  comp hf := by revert hf; rintro ⟨_,_,h⟩ _ hc; exact (h.comp hc).pw
  sum h := by
    choose! a b ht using h
    exact (Twin.sum ht).pw
  pi h := by
    choose a b ht using h
    exact (twin_pi (a := fun p i => a i p) (b := fun p i => b i p) ht).pw
  ed hf := by revert hf; rintro ⟨_,_,h⟩ hI i; exact (h.ed hI i).pw
  eds hf := by revert hf; rintro ⟨_,_,h⟩ hI w; exact (h.eds hI w).pw
  cmAt h _ hp := pw_cmAt h hp
  memLp_slab h := pw_lp h []
  memLp_eds := pw_lp
  dFits_slab h k := (pw_good h k).fits
  dNorm_add_le h h' k := (pw_good h k).dNorm_add (pw_good h' k)
  memLp_cyl h := cylVol_closed.symm ▸ pw_lp (h.mono (subset_univ _)) []

attribute [local instance] pwCore

/-! ### Stokes through the wall -/

lemma to_south (hp : p ∈ iSlab I) : ESU.opposite p ∈ iSlabD I := by
  refine ⟨hp.1, show ESU.z _ ≤ 0 from ?_⟩
  rw [ESU.z_opposite]
  exact neg_nonpos.mpr hp.2

lemma to_north (hp : p ∈ iSlabD I) : ESU.opposite p ∈ iSlab I := by
  refine ⟨hp.1, show 0 ≤ ESU.z _ from ?_⟩
  rw [ESU.z_opposite]
  exact neg_nonneg.mpr hp.2

lemma mp_south (I : Set ℝ) : MeasurePreserving ESU.opposite
    (iSlabVol I) (volESU.restrict (iSlabD I)) := by
  have hv : volESU.restrict (iSlabD I) = (volume.restrict I).prod
      (area3.restrict {q | S3.z q ≤ 0}) :=
    (Measure.prod_restrict (μ := volume) (ν := area3) I {q | S3.z q ≤ 0}).symm
  rw [iSlabVol_eq_prod, hv]
  exact (MeasurePreserving.id _).prod S3.half_mp_neg

lemma emb_invol {M : Type} [MeasurableSpace M] {P : M → M} (hm : Measurable P)
    (hi : Function.Involutive P) : MeasurableEmbedding P :=
  .of_measurable_inverse hm (by rw [hi.surjective.range_eq]; exact MeasurableSet.univ) hm hi

lemma me_opp : MeasurableEmbedding ESU.opposite :=
  emb_invol (mp_south univ).measurable ESU.opposite_opposite

section

open S3
variable [Period] {f a b : Fin 4 → ESU → E}
local notation "J" => (Icc 0 Period.len)

def flux (g : Fin 4 → ESU → E) (t : ℝ) (u : S2) : E :=
  ∑ i : Fin 3, u.val i • g i.succ (t,equator u)

lemma divergence_north (hp : Per (f 0)) (he : ∀ i p, 0 < ESU.z p → f i p = a i p)
    (hc : ∀ i p, p ∈ iSlab J → CmAt ESU 1 (a i) p) :
    ∫ p, ∑ i, Ederiv i (f i) p ∂(iSlabVol J)
    = ∫ t in (0:ℝ)..Period.len, ∫ u, flux a t u ∂area2 := by
  have ht : (fun q => a 0 (Period.len,q)) =ᵐ[area3.restrict {q | 0 ≤ z q}]
      fun q => a 0 (0,q) := ae_half_pos.mono fun q hq => by
    dsimp only
    rw [← he _ (Period.len,q) hq, ← he _ (0,q) hq]
    simpa only [ESU.shift, zero_add] using hp (0,q)
  have h : (fun p => ∑ i, Ederiv i (f i) p) =ᵐ[iSlabVol J] fun p => ∑ i, Ederiv i (a i) p :=
    (ae_pos measurableSet_Icc).mono fun p h => Finset.sum_congr rfl fun i _ =>
      frD_congr _ _ (by
        filter_upwards [SlabLaw.continuous_z.continuousAt (Ioi_mem_nhds h)] with p hp
        exact he _ _ hp)
  rw [integral_congr_ae h, integral_Ediv_iSlab Period.len_pos.le hc, integral_congr_ae ht,
    sub_self, zero_add]
  rfl

omit [Period] in
lemma flux_opp (g : Fin 4 → ESU → E) (t : ℝ) :
    ∫ u, flux (fun i p => g i (ESU.opposite p)) t u ∂area2
    = -(∫ u, flux g t u ∂area2) := by
  have me : MeasurableEmbedding (fun u : S2 => -u) :=
    emb_invol S2.area_mp_neg.measurable (fun u => Subtype.ext (neg_neg u.val))
  have he (u : S2) : equator (-u) = -(equator u) := by
    apply Subtype.ext
    change packQ (-u.val) 0 = -packQ _ _
    funext i
    fin_cases i <;> first | rfl | exact neg_zero.symm
  rw [← S2.area_mp_neg.integral_comp me (flux g t), ← integral_neg]
  have hn (u : S2) : (-u).val = -u.val := rfl
  simp only [flux, ESU.opposite, he, hn, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_neg]

-- Map southern half from northern by the antipodal operation:
-- frame components unchanged, flux reverses sign.

lemma divergence_south (hp : Per (f 0)) (he : ∀ i p, ESU.z p < 0 → f i p = b i p)
    (hc : ∀ i p, p ∈ iSlabD J → CmAt ESU 1 (b i) p) :
    ∫ p, ∑ i, Ederiv i (f i) p ∂(volESU.restrict (iSlabD J))
    = -(∫ t in (0:ℝ)..Period.len, ∫ u, flux b t u ∂area2) := by
  rw [← (mp_south J).integral_comp me_opp]
  simp_rw [← Ederiv_opposite]
  rw [divergence_north (f := fun i p => f i (ESU.opposite p))
    (a := fun i p => b i (ESU.opposite p))]
  · simp_rw [flux_opp b]
    rw [intervalIntegral.integral_neg]
  · exact fun p => hp (ESU.opposite p)
  · exact fun i p hz => he i _ (by rw [ESU.z_opposite]; exact neg_neg_of_pos hz)
  · exact fun i p hz => (hc i _ (to_south hz)).comp p (ESU.cd_opposite p)

lemma int_pw {g : ESU → E} (h : PW univ g) : Integrable g cylVol :=
  memLp_one_iff_integrable.mp h.memLp_cyl

lemma int_Ediv (hf : ∀ i, PW univ (f i)) :
    Integrable (fun p => ∑ i, Ederiv i (f i) p) cylVol :=
  integrable_finsetSum _ fun i _ => int_pw ((hf i).ed isOpen_univ i)

lemma divergence_pw (hf : ∀ i, Twin univ (f i) (a i) (b i)) (hp : Per (f 0))
    (hw : ∀ p, ESU.z p = 0 →
      ∑ i, Ederiv i ESU.z p • a i p = ∑ i, Ederiv i ESU.z p • b i p) :
    ∫ p, ∑ i, Ederiv i (f i) p ∂cylVol = 0 := by
  have he : flux a = flux b := by
    funext t u
    have h := hw (t,equator u) (z_equator u)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => _ • b i _)] at h
    simp only [Ederiv_z, vecT_zero, vecT_succ, Pi.neg_apply, xyz_equator, zero_smul, zero_add,
      neg_smul, Finset.sum_neg_distrib, neg_inj] at h
    exact h
  have hi := int_Ediv (fun i => (hf i).pw)
  rw [cylVol_closed, SlabLaw.split measurableSet_Icc] at hi ⊢
  rw [integral_add_measure (hi.mono_measure (le_add_of_nonneg_right bot_le))
    (hi.mono_measure (le_add_of_nonneg_left bot_le)),
    divergence_north hp (fun i _ hz => (hf i).plus ⟨trivial,hz⟩)
      (fun i _ hx => ((hf i).plus_cm _ ⟨trivial,hx.2⟩).one),
    divergence_south hp (fun i _ hz => (hf i).minus ⟨trivial,hz⟩)
      (fun i _ hx => ((hf i).minus_cm _ ⟨trivial,hx.2⟩).one),
    he, add_neg_cancel]

end

lemma parts_pw [Period] {f a b : Fin 4 → ESU → E}
    (hf : ∀ i, Twin univ (f i) (a i) (b i)) (hp : Per (f 0))
    (hw : ∀ p, ESU.z p = 0 →
      ∑ i, Ederiv i ESU.z p • a i p = ∑ i, Ederiv i ESU.z p • b i p)
    {g : ESU → F} (hg : Cm ESU ∞ g) (hp' : Per g)
    (L : F →L[ℝ] E →L[ℝ] ℂ) :
    ∫ p, L (g p) (∑ i, Ederiv i (f i) p) ∂cylVol
      = ∑ i, -(∫ p, L (Ederiv i g p) (f i p) ∂cylVol) := by
  have c : ContDiff ℝ ∞ (fun x : F × E => L x.1 x.2) :=
    (L.contDiff.comp contDiff_fst).clm_apply contDiff_snd
  have hi (i) : Integrable (fun p => L (Ederiv i g p) (f i p)) cylVol :=
    int_pw ((((Twin.of_cm hg).ed isOpen_univ i).prodMk (hf i)).comp c).pw
  have ht i : Twin univ (fun p => L (g p) (f i p)) (fun p => L (g p) (a i p))
      (fun p => L (g p) (b i p)) :=
    ((Twin.of_cm hg).prodMk (hf i)).comp c
  have hd := divergence_pw ht
    (fun p => by rw [hp', hp])
    (fun p hz => by simp only [← map_smul, ← map_sum, hw p hz])
  have cm : ∀ᵐ p ∂cylVol, ∀ i, CmAt ESU 1 (f i) p := by
    rw [cylVol_closed, eventually_all]
    exact fun i => (pw_good ((hf i).pw.mono (subset_univ _)) 1).cm
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hi i),
    ← zero_sub, ← hd, ← integral_sub (int_Ediv (fun i => (ht i).pw))
      (integrable_finsetSum _ (fun i _ => hi i))]
  apply integral_congr_ae
  filter_upwards [cm] with p hc
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Ederiv
  rw [frD_bilin (hg p).one (hc i), add_sub_cancel_left]

lemma coeff_pw [BaseAPI] [Period] {ι : Type} [Fintype ι]
    {f a b : Fin 4 → ESU → ι → ℂ}
    (hf : ∀ i, Twin univ (f i) (a i) (b i))
    (hp : ∀ i, Per (f i))
    (hw : ∀ p, ESU.z p = 0 →
      ∑ i, Ederiv i ESU.z p • a i p = ∑ i, Ederiv i ESU.z p • b i p) :
    coeff (fun p => ∑ i, Ederiv i (f i) p) = ∑ i, frameOp i (coeff (f i)) := by
  funext q
  rw [coeff_apply (int_Ediv (fun i => (hf i).pw)), Finset.sum_apply]
  simp_rw [frameOp_coeff_apply ((hf _).pw.memLp_cyl)]
  let L : ℂ →L[ℝ] (ι → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).bilinearComp Complex.conjCLE.toContinuousLinearMap
      (ContinuousLinearMap.proj q.2)
  exact parts_pw hf (hp 0) hw (cm_cmode q.1) (cmode_per _) L

/-! ### Periodic extension with norm control -/

section

variable {k : ℕ} {w : List (Fin 4)} {s : Set ESU} {f g : ESU → E}

lemma cont_word (hf : ∀ p ∈ s, CmAt ESU k f p) (hw : w.length ≤ k) :
    ContinuousOn (Ederivs w f) s :=
  fun p hp => ((hf p hp).frDs ESU.isDFrame w (r := 0)
    (by rw [zero_add]; exact_mod_cast hw)).continuousAt.continuousWithinAt

lemma cont_word' (hf : Cm ESU k f) (hw : w.length ≤ k) :
    Continuous (Ederivs w f) :=
  continuousOn_univ.mp (cont_word (fun p _ => hf p) hw)

lemma mem_word (hs : IsCompact s) (hf : ∀ p ∈ s, CmAt ESU k f p)
    (hw : w.length ≤ k) {q : ENNReal} :
    MemLp (Ederivs w f) q (volESU.restrict s) := by
  have := fin_vol hs
  have ae := ae_restrict_mem (μ := volESU) hs.measurableSet
  obtain ⟨B,hb⟩ := hs.exists_bound_of_continuousOn (cont_word hf hw)
  exact MemLp.of_bound (aeSM_Ederivs (ae.mono hf) hw) B (ae.mono hb)

lemma word_congr (hs : s ⊆ closure (interior s))
    (hf : ∀ p ∈ s, CmAt ESU k f p) (hg : ∀ p ∈ s, CmAt ESU k g p)
    (he : EqOn f g s) (hw : w.length ≤ k) : EqOn (Ederivs w f) (Ederivs w g) s :=
  EqOn.of_subset_closure (fun _ hp => frDs_congr _ _
    (eventually_of_mem (mem_interior_iff_mem_nhds.mp hp) (fun _ hx => he hx)))
    (cont_word hf hw) (cont_word hg hw) interior_subset hs

omit [NormedSpace ℝ E] in
lemma lp_sub {μ ν : Measure ESU} {q : ENNReal} (hg : MemLp g q ν)
    (h : μ ≤ ν) (he : f =ᵐ[μ] g) :
    lpNorm f q μ ≤ lpNorm g q ν := by
  rw [lpNorm, eLpNorm_congr_ae he]
  exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_measure _ h)

omit [NormedSpace ℝ E] in
lemma lp_mp {μ ν : Measure ESU} {q : ENNReal} {P : ESU → ESU} (h : MeasurePreserving P μ ν)
    (hg : MemLp g q ν) :
    lpNorm (g ∘ P) q μ = lpNorm g q ν := by
  rw [lpNorm, lpNorm, eLpNorm_comp_measurePreserving hg.aestronglyMeasurable h]

omit [NormedSpace ℝ E] in
lemma lp_cell [BaseAPI] [Period] (hg : Per g) (hc : Continuous g) (q : ENNReal) (a : ℝ) :
    lpNorm g q (cellVol a) = lpNorm g q cylVol := by
  have he : g ∘ cylWrap = g := funext hg.wrap
  nth_rw 1 [← he]
  exact lp_mp (mp_cylWrap a) (memLp_cylVol hc)

variable [HalfTheory]

structure Periodizes [Period] (k : ℕ) (s : Set ESU) (f g : ESU → E) : Prop where
  cm : Cm ESU k g
  per : Per g
  point {w : List (Fin 4)} (hw : w.length ≤ k) {p} (hp : p ∈ s) :
    ∃ x, Ederivs w f p = Ederivs w g x
  lp {w : List (Fin 4)} (hw : w.length ≤ k) (q : ENNReal) :
    lpNorm (Ederivs w f) q (volESU.restrict s) ≤ lpNorm (Ederivs w g) q cylVol
  norm : dNorm k cylVol g ≤ extCost k * dNorm k (volESU.restrict s) f
  time : dTimeNorm k cylVol g ≤ extCost k * dTimeNorm k (volESU.restrict s) f
  two : lpNorm g 2 cylVol ≤ extCost 0 * lpNorm f 2 (volESU.restrict s)
  sup {B : ℝ} (hb : ∀ p ∈ s, ‖f p‖ ≤ B) (p) : ‖g p‖ ≤ extCost 0 * B

-- A compact domain supporting periodic extension with these estimates.
-- We needn't specify the period, nor even a pointwise extension map:
-- all that matters is controlling both sup and all Lᵖ norms.

structure Room (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set ESU) : Prop where
  compact : IsCompact s
  nonempty : s.Nonempty
  periodic {k : ℕ} {f : ESU → E} (hf : ∀ p ∈ s, CmAt ESU k f p) :
    ∃ (_ : Period) (g : ESU → E), Periodizes k s f g

variable [BaseAPI]

lemma room_of_wrap {T : (ESU → E) → ESU → E}
    (hs : IsCompact s) (hn : s.Nonempty) (hd : s ⊆ closure (interior s))
    (hext : SlabExtension extCost T s univ (volESU.restrict s) volESU)
    (hid : ∀ f, EqOn (T f) f s)
    {c : ℝ} [Period] (hi : s ⊆ Slab (Icc c (c + Period.len)))
    (hwrap : ∀ f, Wraps c (T f)) :
    Room E s := by
  refine ⟨hs, hn, ?_⟩
  intro k f hf
  have ho : CmOn ESU k f s := fun p hp => (hf p hp).cmWithinAt
  have hk : (k:ℕ∞ω) ≤ ∞ := by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
  let g := wrap c (T f)
  have hc : Cm ESU k g := (hwrap f).cm (fun p => hext.cmAt hk hf p trivial)
  have hp : Per g := per_wrap _ _
  have cell {w : List (Fin 4)} (hw : w.length ≤ k) (q : ENNReal) :
      lpNorm (Ederivs w g) q cylVol = lpNorm (Ederivs w g) q (cellVol c) :=
    (lp_cell (hp.ederivs _ (hc.of_le (by exact_mod_cast hw))) (cont_word' hc hw) q c).symm
  have he : EqOn f g s := fun p px =>
    (((hwrap f).eventuallyEq (hi px)).self_of_nhds.trans (hid f px)).symm
  have point {w} := word_congr (w := w) hd hf (fun p _ => hc p) he
  have up {w : List (Fin 4)} (hw : w.length ≤ k) :
      lpNorm (Ederivs w g) 2 cylVol ≤ lpNorm (Ederivs w (T f)) 2 volESU := by
    rw [cell hw, cellVol_closed]
    exact lp_sub (hext.fits ho w hw) Measure.restrict_le_self
      ((ae_restrict_mem (ms_slab measurableSet_Icc)).mono fun _ px =>
        frDs_congr _ _ ((hwrap f).eventuallyEq px))
  refine ⟨inferInstance, g, hc, hp, fun hw _ px => ⟨_, point hw px⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw q
    rw [cell hw, cellVol_closed]
    exact lp_sub (mem_word (compact_slab isCompact_Icc) (fun p _ => hc p) hw)
      (Measure.restrict_mono hi le_rfl) ((ae_restrict_mem hs.measurableSet).mono fun _ hx => point hw hx)
  · apply le_trans _ (hext.norm_le ho)
    exact Finset.sum_le_sum fun w hw => up (mem_frameWords.mp hw)
  · apply le_trans _ (hext.time_le ho)
    refine Finset.sum_le_sum fun j hj => up ?_
    rw [List.length_replicate]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  · apply (up (w := []) k.zero_le).trans
    have h := hext.norm_le (k := 0) (ho.of_le (by simp))
    rw [dNorm_zero, dNorm_zero] at h
    exact h
  · intro B hb p
    exact hext.sup_le ((norm_nonneg _).trans (hb _ hn.choose_spec)) hb _ trivial

lemma room_of_extension {T : (ESU → E) → ESU → E}
    (hs : IsCompact s) (hn : s.Nonempty) (hd : s ⊆ closure (interior s))
    (hext : SlabExtension extCost T s univ (volESU.restrict s) volESU)
    (hid : ∀ f, EqOn (T f) f s)
    {a b : ℝ} (hab : a ≤ b) (hi : s ⊆ Slab (Icc a b))
    (hsupp : ∀ f p, p.1 ∉ Icc (a-1/8) (b+1/8) → T f p = 0) :
    Room E s := by
  let : Period := ⟨b - a + 2, by linarith⟩
  have hl : b - a + 2 ≤ Period.len :=
    le_mul_of_one_le_left (by linarith) (by linarith [Real.two_le_pi])
  refine room_of_wrap (c := a-1) hs hn hd hext hid ?_ ?_
  · exact fun _ px => ⟨(sub_le_self _ zero_le_one).trans (hi px).1,
      (hi px).2.trans (by linarith)⟩
  · exact fun f => Wraps.of_supp (a := a-1/8) (b := b+1/8) (by linarith) (by linarith)
      fun p h => by_contra fun hp => h (hsupp f p hp)

lemma room_slab {a b : ℝ} (h : a+1/4 ≤ b) : Room E (Slab (Icc a b)) := by
  have lt : a < b := by linarith
  refine room_of_extension (compact_slab isCompact_Icc) ⟨(a,1), le_rfl, lt.le⟩ ?_
    (slabExtension h) (fun _ _ hp => slabExt_mem hp) lt.le Subset.rfl
    (fun _ _ hp => slabExt_far lt.le hp)
  rw [slab_prod_space, interior_prod_eq, interior_Icc, interior_univ, closure_prod_eq,
    closure_Ioo lt.ne, closure_univ]

lemma room_iSlab {a b : ℝ} (h : a+1/4 ≤ b) : Room E (iSlab (Icc a b)) := by
  have lt : a < b := by linarith
  refine room_of_extension (compact_half isCompact_Icc)
    ⟨(a,1), ⟨le_rfl,lt.le⟩, show 0 ≤ (1:ℝ) from zero_le_one⟩ (thick_iSlab ?_)
    (iSlabExtension h) (fun _ _ hp => iSlabExt_mem hp) lt.le (fun _ hp => hp.1)
    (fun _ _ hp => iSlabExt_far lt.le hp)
  rw [interior_Icc, closure_Ioo lt.ne]

end

lemma room_d [HalfTheory] [BaseAPI] {a b : ℝ} (h : a+1/4 ≤ b) :
    Room E (iSlabD (Icc a b)) := by
  let U := iSlab (Icc a b)
  let D := iSlabD (Icc a b)
  have hd : IsCompact D := compact_d isCompact_Icc
  have hu : Room E U := room_iSlab h
  obtain ⟨x,hx⟩ := hu.nonempty
  refine ⟨hd, ⟨_, to_south hx⟩, ?_⟩
  intro k f hf
  let f' := f ∘ ESU.opposite
  have hf' : ∀ p ∈ U, CmAt ESU k f' p :=
    fun p px => (hf _ (to_south px)).comp p (ESU.cd_opposite p)
  obtain ⟨P,g,hg⟩ := hu.periodic hf'
  have he (w) : Ederivs w f' = Ederivs w f ∘ ESU.opposite := funext (Ederivs_opposite _ _)
  have lp {w : List (Fin 4)} (hw : w.length ≤ k) (q : ENNReal) :
      lpNorm (Ederivs w f') q (volESU.restrict U) =
      lpNorm (Ederivs w f) q (volESU.restrict D) := by
    rw [he]
    exact lp_mp (mp_south _) (mem_word hd hf hw)
  have norm : dNorm k (volESU.restrict U) f' = dNorm k (volESU.restrict D) f :=
    Finset.sum_congr rfl fun w hw => lp (mem_frameWords.mp hw) _
  have time : dTimeNorm k (volESU.restrict U) f' = dTimeNorm k (volESU.restrict D) f :=
    Finset.sum_congr rfl fun j hj => lp
      (by rw [List.length_replicate]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _
  refine ⟨P, g, hg.cm, hg.per, ?_, fun hw q => (lp hw q).symm.le.trans (hg.lp hw q),
    hg.norm.trans_eq (congrArg _ norm), hg.time.trans_eq (congrArg _ time),
    hg.two.trans_eq (congrArg _ (lp (w := []) k.zero_le 2)), ?_⟩
  · intro w hw p px
    obtain ⟨q,hq⟩ := hg.point hw (to_north px)
    rw [he, Function.comp_apply, ESU.opposite_opposite] at hq
    exact ⟨_, hq⟩
  · exact fun hb => hg.sup fun _ px => hb _ (to_south px)

/-! ### Two spectral estimates -/

open Micro

lemma ratio {j k : ℕ} (hj : j ≤ k) : (j:ℝ) / k ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)⟩

lemma ratio_mul {j k : ℕ} (hj : j ≤ k) : (k:ℝ) * ((j:ℝ)/k) = j := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · rw [Nat.eq_zero_of_le_zero hj]
    simp
  · exact mul_div_cancel₀ _ (by positivity)

section
variable [Period] [BaseAPI] {k : ℕ} {u : CField Unit} {g : ESU → Arr Unit}

lemma ball_time_aux {A : ℝ}
    (h : ∀ j ≤ k, Ball 1 (framesOp (List.replicate j 0) u) A)
    {m j : ℕ} (hj : m+j ≤ k) :
    Ball (temp m) (framesOp (List.replicate j 0) u) (3 ^ m * A) := by
  induction m generalizing j with
  | zero =>
    rw [Nat.cast_zero, SobWt.zero, pow_zero, one_mul]
    exact h j (by omega)
  | succ m ih =>
    have a := ih (j := j) (by omega)
    have b := ih (j := j+1) (by omega)
    rw [List.replicate_succ, framesOp_cons_ap] at b
    rw [Nat.cast_succ, pow_succ', mul_assoc]
    apply ((energy_temp _).ball a (fun _ => b)).mono
    rw [Fintype.sum_unique, Real.sqrt_le_iff]
    refine ⟨mul_nonneg (by norm_num) a.nonneg, ?_⟩
    generalize 3 ^ m * A = x
    nlinarith only [sq_nonneg x]

lemma ball_time (hp : Per g) (hc : Cm ESU k g)
    {T : ℝ} (ht : ∀ j ≤ k, lpNorm (Ederivs (List.replicate j 0) g) 2 cylVol ≤ T) :
    Ball (temp k) (coeff g) (3 ^ k * T) := by
  have h (j) (hj : j ≤ k) : Ball 1 (framesOp (List.replicate j 0) (coeff g)) T := by
    have hw : (List.replicate j (0 : Fin 4)).length ≤ k := by simpa
    rw [← coeff_Ederivs hp _ (hc.of_le (by exact_mod_cast hw))]
    have hm := memLp_cylVol (p := 2) (cont_word' hc hw)
    refine (fits_coeff hm).self.mono ((wnorm_coeff_le hm).trans ?_)
    simpa using ht j hj
  simpa [framesOp_nil] using ball_time_aux h (m := k) (j := 0) le_rfl

lemma ball_full (hp : Per g) (hc : Cm ESU k g)
    {D : ℝ} (hd : ∀ w : List (Fin 4), w.length ≤ k → lpNorm (Ederivs w g) 2 cylVol ≤ D) :
    Ball (full k) (coeff g) (3 ^ k * D) := by
  simpa using ball_full_coeff hp hc hd

-- Applying a word to a full × temporal mixed weight.

lemma mixed_ap {A s t : ℝ} (h : Ball (full s * temp t) u A) (w : List (Fin 4)) :
    Ball (full (s - w.length + w.count 0) * temp (t - w.count 0)) (framesOp w u) A := by
  induction w with
  | nil => simpa [framesOp_nil]
  | cons i w ih =>
    rw [framesOp_cons_ap, List.length_cons, Nat.cast_add, Nat.cast_one,
      List.count_cons]
    simp only [beq_iff_eq]
    split
    · subst i
      apply (energy_frameOp_time _).ap ()
      rw [mul_assoc, ← SobWt.add, Nat.cast_add, Nat.cast_one, ← sub_sub t, sub_add_cancel]
      rw [show s - (w.length + (1:ℝ)) + (w.count 0 + (1:ℝ)) =
        s - w.length + w.count 0 from by ring]
      exact ih
    · apply (energy_frameOp ((radial_full _).mul (radial_temp _))).ap i
      rw [mul_right_comm, ← SobWt.add, Nat.add_zero, add_right_comm, ← sub_sub, sub_add_cancel]
      exact ih

lemma mixed_idx {w : List (Fin 4)} (hw : w.length ≤ k) {A B : ℝ}
    (h : Ball (full k) u A) (ht : Ball (temp k) u B) :
    Ball 1 (framesOp w u)
      (A ^ (1 - (w.count 0 : ℝ)/k) * B ^ ((w.count 0 : ℝ)/k)) := by
  have hj : w.count 0 ≤ k := List.count_le_length.trans hw
  have f := h.interp ht (ratio hj)
  rw [Wt.mix, ← SobWt.mul, ← SobWt.mul, mul_sub, mul_one, ratio_mul hj] at f
  have a := mixed_ap f w
  rw [sub_right_comm, sub_add_cancel, sub_self, SobWt.zero, mul_one] at a
  exact a.wmono (full.one_le (sub_nonneg.mpr (by exact_mod_cast hw)))

lemma line_mix (hp : Per g) (hc : Cm ESU k g)
    {D T : ℝ}
    (hd : ∀ w : List (Fin 4), w.length ≤ k → lpNorm (Ederivs w g) 2 cylVol ≤ D)
    (ht : ∀ j ≤ k, lpNorm (Ederivs (List.replicate j 0) g) 2 cylVol ≤ T)
    {w : List (Fin 4)} (hw : w.length ≤ k) :
    lpNorm (Ederivs w g) 2 cylVol ≤
      (3 ^ k * D) ^ (1 - (w.count 0 : ℝ)/k) * (3 ^ k * T) ^ ((w.count 0 : ℝ)/k) := by
  apply (lpNorm_le_wnorm_coeff (memLp_cylVol (cont_word' hc hw))).trans
  rw [coeff_Ederivs hp w (hc.of_le (by exact_mod_cast hw))]
  exact (mixed_idx hw (ball_full hp hc hd) (ball_time hp hc ht)).wnorm_le

lemma line_sup (hp : Per g) (hc : Cm ESU k g)
    {D : ℝ} (hd : ∀ w : List (Fin 4), w.length ≤ k → lpNorm (Ederivs w g) 2 cylVol ≤ D)
    {w : List (Fin 4)} (hw : w.length + 3 ≤ k) (p) :
    ‖Ederivs w g p‖ ≤ 16 * (3 ^ k * D) := by
  have h := (ball_full hp hc hd).wmono (full.mono
    (show (w.length:ℝ) + 3 ≤ k from by exact_mod_cast hw))
  rw [← toFn_coeff hp hc.continuous]
  exact (norm_Ederivs_toFn_le w h.fits p).trans (by gcongr; exact h.wnorm_le)

end

/-! ### Scalar testing -/

abbrev Probe (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {L : E →L[ℝ] ℝ // ‖L‖ ≤ 1}

lemma probe_small (L : Probe E) (x : E) : ‖L.val x‖ ≤ ‖x‖ :=
  (L.val.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) L.property)

lemma probe_test (x : E) : ∃ L : Probe E, ‖L.val x‖ = ‖x‖ := by
  obtain ⟨L,h,h'⟩ := exists_dual_vector'' ℝ x
  refine ⟨⟨L,h⟩, ?_⟩
  change ‖L x‖ = _
  rw [h']
  exact Real.norm_of_nonneg (norm_nonneg x)

lemma test_many [FiniteDimensional ℝ E] :
    ∃ s : Finset (Probe E), ∀ x, ‖x‖ ≤ 2 * ∑ L ∈ s, ‖L.val x‖ := by
  let U (L : Probe E) := {x | ‖x‖ < 2 * ‖L.val x‖}
  have cov : Metric.sphere 0 1 ⊆ ⋃ L, U L := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    obtain ⟨L,hL⟩ := probe_test x
    exact mem_iUnion.mpr ⟨L, show ‖x‖ < 2 * ‖L.val x‖ from by rw [hL,hx]; norm_num⟩
  obtain ⟨s,hs⟩ := (isCompact_sphere _ _).elim_finite_subcover U
    (fun L => isOpen_lt continuous_norm (continuous_const.mul L.val.continuous.norm)) cov
  refine ⟨s, fun x => ?_⟩
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · rw [← hx]
    positivity
  let c := ‖x‖⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hx' : c • x ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
    exact inv_mul_cancel₀ hx.ne'
  obtain ⟨L,hL,h⟩ := mem_iUnion₂.mp (hs hx')
  change ‖c • x‖ < 2 * ‖L.val (c • x)‖ at h
  rw [map_smul, norm_smul, norm_smul, mul_left_comm (2:ℝ), Real.norm_of_nonneg hc.le] at h
  apply ((mul_lt_mul_iff_right₀ hc).mp h).le.trans
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun L : Probe E => ‖L.val x‖)
    (fun _ _ => norm_nonneg _) hL) zero_le_two

variable {μ : Measure ESU} {q : ENNReal}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma lp_dom {f : ESU → E} {g : ESU → F}
    (hf : MemLp f q μ) (hg : MemLp g q μ) (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    lpNorm f q μ ≤ lpNorm g q μ := by
  exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
    (eLpNorm_mono_ae hf.aestronglyMeasurable (Eventually.of_forall h))

variable (E) in
def detectCost [FiniteDimensional ℝ E] : ℝ := max 1 (2 * (test_many (E := E)).choose.card)

lemma detect_lp [FiniteDimensional ℝ E] {f : ESU → E} (hf : MemLp f q μ) (hq : 1 ≤ q)
    {B : ℝ} (hb : ∀ L : Probe E, lpNorm (L.val ∘ f) q μ ≤ B) :
    lpNorm f q μ ≤ detectCost E * B := by
  let s := (test_many (E := E)).choose
  have hm (L : Probe E) : MemLp (L.val ∘ f) q μ := L.val.comp_memLp' hf
  let g (L : Probe E) (p) := ‖(L.val ∘ f) p‖
  have hg (L) : MemLp (g L) q μ := (hm L).norm
  have hs : MemLp (∑ L ∈ s, g L) q μ := by
    rw [Finset.sum_fn]
    exact memLp_finsetSum s (fun L _ => hg L)
  apply (lp_dom hf (hs.const_smul (2:ℝ)) (fun x => by
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact (test_many.choose_spec (f x)).trans (le_abs_self _))).trans
  rw [lpNorm_const_smul]
  simp only [coe_nnnorm, Real.norm_of_nonneg zero_le_two]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 (2 * (s.card:ℝ)))
    (lpNorm_nonneg.trans (hb (probe_test (0:E)).choose)))
  rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine mul_le_mul_of_nonneg_left ((lpNorm_sum_le (fun L _ => hg L) hq).trans ?_) zero_le_two
  exact Finset.sum_le_sum fun L _ => (lpNorm_norm (hm L).aestronglyMeasurable q).trans_le (hb L)

/-! ### Periodic fields, and vector extension of the spectral estimates -/

variable [Period] {k : ℕ} {w : List (Fin 4)}

structure Cyc (k : ℕ) (f : ESU → E) : Prop where
  per : Per f
  cm : Cm ESU k f

namespace Cyc

variable {f : ESU → E}

lemma post (hf : Cyc k f) (L : E →L[ℝ] F) : Cyc k (L ∘ f) :=
  ⟨fun p => congrArg L (hf.per p), hf.cm.postcomp L.contDiff⟩

lemma post_word (hf : Cyc k f) (L : E →L[ℝ] F) (hw : w.length ≤ k) :
    Ederivs w (L ∘ f) = L ∘ Ederivs w f :=
  funext fun p => ESU.isDFrame.frDs_clm _ ((hf.cm p).of_le (by exact_mod_cast hw)) L

variable [BaseAPI]

lemma mem_word (hf : Cyc k f) (hw : w.length ≤ k) : MemLp (Ederivs w f) q cylVol :=
  memLp_cylVol (cont_word' hf.cm hw)

lemma mem (hf : Cyc k f) : MemLp f q cylVol := memLp_cylVol hf.cm.continuous

lemma per_word (hf : Cyc k f) (hw : w.length ≤ k) : Per (Ederivs w f) :=
  hf.per.ederivs _ (hf.cm.of_le (by exact_mod_cast hw))

lemma lp_post (hf : Cyc k f) {L : E →L[ℝ] F} (hl : ∀ x, ‖L x‖ ≤ ‖x‖) (hw : w.length ≤ k) :
    lpNorm (Ederivs w (L ∘ f)) q cylVol ≤ lpNorm (Ederivs w f) q cylVol := by
  apply lp_dom ((hf.post L).mem_word hw) (hf.mem_word hw)
  rw [hf.post_word _ hw]
  exact fun _ => hl _

def ray (L : Probe E) : E →L[ℝ] Arr Unit :=
  .pi fun _ => Complex.ofRealCLM.comp L.val

omit [Period] [BaseAPI] in
lemma ray_eq (L : Probe E) (x : E) : ‖ray L x‖ = ‖L.val x‖ := by
  change ‖fun _ : Unit => (L.val x : ℂ)‖ = _
  simp

omit [Period] [BaseAPI] in
lemma ray_small (L : Probe E) (x : E) : ‖ray L x‖ ≤ ‖x‖ :=
  (ray_eq L x).trans_le (probe_small L x)

lemma sup (hf : Cyc k f) {D : ℝ} (hd : dNorm k cylVol f ≤ D)
    (hw : w.length + 3 ≤ k) (p) :
    ‖Ederivs w f p‖ ≤ 16 * (3 ^ k * D) := by
  obtain ⟨L,he⟩ := probe_test (Ederivs w f p)
  have h := hf.post (ray L)
  have he' := line_sup h.per h.cm
    (fun _ hu => (hf.lp_post (ray_small _) hu).trans ((dNorm_bound hu).trans hd)) hw p
  rwa [hf.post_word _ (show w.length ≤ k from by omega), Function.comp_apply, ray_eq, he] at he'

lemma mixed [FiniteDimensional ℝ E]
    (hf : Cyc k f) {D T : ℝ} (hd : dNorm k cylVol f ≤ D) (ht : dTimeNorm k cylVol f ≤ T)
    (hw : w.length ≤ k) :
    lpNorm (Ederivs w f) 2 cylVol ≤ detectCost E *
      ((3 ^ k * D) ^ (1 - (w.count 0 : ℝ)/k) * (3 ^ k * T) ^ ((w.count 0 : ℝ)/k)) := by
  apply detect_lp (hf.mem_word hw) (by norm_num)
  intro L
  have h := hf.post (ray L)
  refine le_trans (lp_dom (L.val.comp_memLp' (hf.mem_word hw)) (h.mem_word hw) ?_)
    (line_mix h.per h.cm
      (fun _ hu => (hf.lp_post (ray_small _) hu).trans ((dNorm_bound hu).trans hd))
      ?_ hw)
  · rw [hf.post_word _ hw]
    exact fun _ => (ray_eq ..).ge
  · intro j hj
    apply (hf.lp_post (ray_small _) (by simpa)).trans
    apply le_trans _ ht
    exact Finset.single_le_sum (f := fun j => lpNorm (Ederivs (List.replicate j 0) f) 2 cylVol)
      (fun _ _ => lpNorm_nonneg) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))

end Cyc

end Local

namespace Local
/-! ### Interpolation and completion -/

variable {E : Type} [NormedAddCommGroup E]
variable {a b c r : ℝ}

/-! ### Hölder in reciprocal notation -/

def expon (a : ℝ) : ENNReal := (ENNReal.ofReal a)⁻¹

@[simp] lemma expon_zero : expon 0 = ⊤ := by simp [expon]
@[simp] lemma expon_one : expon 1 = 1 := by simp [expon]
@[simp] lemma expon_half : expon (1/2) = 2 := by simp [expon]

lemma one_le_expon (ha : a ≤ 1) : 1 ≤ expon a := by
  rw [← expon_one]
  exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ha)

lemma expon_mul (ha : 0 ≤ a) (hr : 0 < r) :
    expon (a*r) * ENNReal.ofReal r = expon a := by
  rw [expon, ENNReal.ofReal_mul ha,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
  rfl

lemma triple (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.HolderTriple (expon a) (expon b) (expon (a+b)) :=
  ⟨by simp only [expon, inv_inv, ENNReal.ofReal_add ha hb]⟩

abbrev size (μ : Measure ESU) (a : ℝ) (f : ESU → E) : ℝ :=
  lpNorm f (expon a) μ

lemma size_nn (μ : Measure ESU) (a : ℝ) (f : ESU → E) : 0 ≤ size μ a f :=
  lpNorm_nonneg

section

variable {μ : Measure ESU}

lemma size_zero {f : ESU → E} {B : ℝ} (hB : 0 ≤ B) (h : ∀ᵐ p ∂μ, ‖f p‖ ≤ B) :
    size μ 0 f ≤ B := by
  rw [size, expon_zero]
  by_cases hf : AEStronglyMeasurable f μ
  · rw [lpNorm, eLpNorm_exponent_top hf]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h)).trans_eq
      (ENNReal.toReal_ofReal hB)
  · rwa [lpNorm_of_not_aestronglyMeasurable hf]

variable {f g : ESU → ℝ}

lemma size_mul (hf : MemLp f (expon a) μ) (hg : MemLp g (expon b) μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    size μ (a+b) (fun p => f p * g p) ≤ size μ a f * size μ b g := by
  unfold size
  unfold lpNorm
  rw [← ENNReal.toReal_mul]
  have := triple ha hb
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne)
    (by
      have h := eLpNorm_smul_le_mul_eLpNorm (p := expon a) (q := expon b) (r := expon (a+b))
        hf.aestronglyMeasurable hg.aestronglyMeasurable
      exact h)

lemma size_prod [IsFiniteMeasure μ] {ι : Type} (s : Finset ι)
    {f : ι → ESU → ℝ} {a : ι → ℝ} (hf : ∀ i, MemLp (f i) (expon (a i)) μ)
    (ha : ∀ i, 0 ≤ a i) :
    MemLp (fun p => ∏ i ∈ s, f i p) (expon (∑ i ∈ s, a i)) μ ∧
    size μ (∑ i ∈ s, a i) (fun p => ∏ i ∈ s, f i p) ≤ ∏ i ∈ s, size μ (a i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact ⟨memLp_const _, size_zero zero_le_one (.of_forall (by simp))⟩
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    have h : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun _ _ => ha _
    have := triple (ha i) h
    exact ⟨(hf i).fun_mul ih.1, (size_mul (hf i) ih.1 (ha i) h).trans
      (mul_le_mul_of_nonneg_left ih.2 lpNorm_nonneg)⟩

end

lemma cont_pow {f : ESU → ℝ} (hf : Continuous f) (hr : 0 ≤ r) :
    Continuous (fun p => ‖f p‖ ^ r) :=
  hf.norm.rpow_const (fun _ => Or.inr hr)

section

variable [Period] [BaseAPI] {f : ESU → ℝ}

lemma size_pow_eq (hf : Continuous f) (ha : 0 ≤ a) (hr : 0 < r) :
    size cylVol (a*r) (fun p => ‖f p‖ ^ r) = size cylVol a f ^ r := by
  have m := (memLp_cylVol (p := 2) hf).aestronglyMeasurable
  have n := (memLp_cylVol (p := 2) (cont_pow hf hr.le)).aestronglyMeasurable
  unfold size
  rw [lpNorm, eLpNorm_norm_rpow f m hr, expon_mul ha hr, lpNorm, ENNReal.toReal_rpow]

lemma size_pow (hf : Continuous f) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    size cylVol (a*r) (fun p => ‖f p‖ ^ r) ≤ size cylVol a f ^ r := by
  rcases hr.eq_or_lt with rfl|hr
  · simp only [mul_zero, Real.rpow_zero]
    exact size_zero zero_le_one (.of_forall (by simp))
  · exact (size_pow_eq hf ha hr).le

lemma size_interp (hf : Continuous f) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r ∈ Icc (0:ℝ) 1) :
    size cylVol (a*(1-r)+b*r) f ≤
      size cylVol a f ^ (1-r) * size cylVol b f ^ r := by
  have hl := sub_nonneg.mpr hr.2
  have h := size_mul (memLp_cylVol (cont_pow hf hl)) (memLp_cylVol (cont_pow hf hr.1))
    (mul_nonneg ha hl) (mul_nonneg hb hr.1)
  have he (p) : ‖f p‖ ^ (1-r) * ‖f p‖ ^ r = ‖f p‖ := by
    rw [← Real.rpow_add' (norm_nonneg _) (by rw [sub_add_cancel]; exact one_ne_zero),
      sub_add_cancel, Real.rpow_one]
  simp_rw [he] at h
  unfold size at h
  rw [lpNorm_norm (memLp_cylVol (p := 2) hf).aestronglyMeasurable] at h
  exact h.trans (mul_le_mul (size_pow hf ha hl) (size_pow hf hb hr.1)
    lpNorm_nonneg (Real.rpow_nonneg lpNorm_nonneg _))

lemma size_mid (hf : Continuous f) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 2*c) :
    size cylVol c f ^ 2 ≤ size cylVol a f * size cylVol b f := by
  have h := size_interp hf ha hb (r := 1/2) ⟨by norm_num, by norm_num⟩
  rw [show a * (1-1/2) + b*(1/2) = c from by linarith only [he],
    show (1:ℝ) - 1/2 = 1/2 from by norm_num,
    ← Real.mul_rpow lpNorm_nonneg lpNorm_nonneg, ← Real.sqrt_eq_rpow] at h
  exact (Real.le_sqrt lpNorm_nonneg (mul_nonneg lpNorm_nonneg lpNorm_nonneg)).mp h

end

/-! ### The integration-by-parts step -/

def bend (r x : ℝ) : ℝ := x * ‖x‖ ^ r

lemma bend_deriv (hr : 0 ≤ r) (x : ℝ) :
    HasDerivAt (bend r) ((1+r)*‖x‖^r) x := by
  have hexp : 1 ≤ 1 + r := le_add_of_nonneg_right hr
  have pos (hx : 0 ≤ x) :
      HasDerivWithinAt (bend r) ((1+r)*‖x‖^r) (Ici 0) x := by
    have e (t : ℝ) (ht : 0 ≤ t) : bend r t = t ^ (1+r) := by
      rw [bend, Real.norm_of_nonneg ht,
        Real.rpow_add' ht (by positivity), Real.rpow_one]
    have d := Real.hasDerivAt_rpow_const (x := x) (Or.inr hexp)
    rw [add_sub_cancel_left] at d
    rw [Real.norm_of_nonneg hx]
    exact d.hasDerivWithinAt.congr e (e x hx)
  have neg (hx : x ≤ 0) :
      HasDerivWithinAt (bend r) ((1+r)*‖x‖^r) (Iic 0) x := by
    have e (t : ℝ) (ht : t ≤ 0) : bend r t = -((-t) ^ (1+r)) := by
      rw [bend, Real.norm_of_nonpos ht,
        Real.rpow_add' (neg_nonneg.mpr ht) (by positivity), Real.rpow_one, neg_mul, neg_neg]
    have d := ((hasDerivAt_id' x).neg.rpow_const (Or.inr hexp)).neg
    simp only [add_sub_cancel_left, one_mul, neg_mul, neg_neg] at d
    rw [Real.norm_of_nonpos hx]
    exact d.hasDerivWithinAt.congr e (e x hx)
  rcases lt_trichotomy x 0 with hx|hx|hx
  · exact (neg hx.le).hasDerivAt (Iic_mem_nhds hx)
  · exact ((neg hx.le).union (pos hx.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · exact (pos hx.le).hasDerivAt (Ici_mem_nhds hx)

lemma bend_c (hr : 0 ≤ r) : ContDiff ℝ 1 (bend r) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (bend_deriv hr x).differentiableAt, ?_⟩
  rw [funext (fun x => (bend_deriv hr x).deriv)]
  exact continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hr)

section

variable [Period] {f : ESU → ℝ}

lemma per_ibp (hf : Cyc 1 f) (i : Fin 4) :
    ∫ p, Ederiv i f p ∂cylVol = 0 := by
  have cm : Cm ESU 1 f := hf.cm
  rw [cylVol_closed]
  induction i using Fin.cases with
  | zero =>
    rw [integral_Ederiv_time_slab Period.len_pos.le (fun p _ => cm p)]
    have he (q) : f (Period.len,q) = f (0,q) := by
      simpa only [ESU.shift, zero_add] using hf.per (0,q)
    simp only [he, sub_self]
  | succ i => exact integral_Ederiv_space_slab isCompact_Icc (fun p _ => cm p) i

variable [BaseAPI]

lemma size_pow_mass (hf : Continuous f) (hr : 0 < r) (he : c*r = 1) (hc : 0 ≤ c) :
    size cylVol c f ^ r = ∫ p, ‖f p‖ ^ r ∂cylVol := by
  rw [← size_pow_eq hf hc hr, he, size, expon_one,
    lpNorm_one_eq_integral_norm (memLp_cylVol (p := 2) (cont_pow hf hr.le)).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun p =>
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))

lemma per_power (i : Fin 4) {g : ESU → ℝ} (hf : Cyc 1 f) (hg : Cyc 1 g)
    (ed : Ederiv i f = g) (hr : 0 ≤ r) :
    ∫ p, ‖g p‖^(2+r) ∂cylVol =
      -(1+r)*(∫ p, f p * Ederiv i g p * ‖g p‖^r ∂cylVol) := by
  have hm : Cm ESU 1 f := hf.cm
  have hn : Cm ESU 1 g := hg.cm
  have hc := hn.postcomp (bend_c hr)
  have h := per_ibp (f := fun p => f p * bend r (g p))
    ⟨fun p => by rw [hf.per,hg.per], hm.mul hc⟩ i
  have e : Ederiv i (fun p => f p * bend r (g p)) = fun p =>
      ‖g p‖^(2+r) + (1+r)*(f p * Ederiv i g p * ‖g p‖^r) := by
    funext p
    unfold Ederiv at *
    have d := bend_deriv hr (g p)
    have hc' : CmAt ESU 1 (fun p => bend r (g p)) p := hc p
    rw [frD_mul _ (hm p) hc', ed,
        frD_postcomp _ (hn p) d.differentiableAt, d.hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        bend, Real.rpow_add' (norm_nonneg _) (by positivity), Real.rpow_two, Real.norm_eq_abs, sq_abs]
    ring
  have hi {v : ESU → ℝ} (hv : Continuous v) : Integrable v cylVol :=
    memLp_one_iff_integrable.mp (memLp_cylVol hv)
  have hd : Continuous (Ederiv i g) := cont_word' hg.cm (w := [i]) le_rfl
  rw [e, integral_add (hi (cont_pow hn.continuous (by positivity)))
    (hi (v := fun p => (1+r) * (f p * Ederiv i g p * ‖g p‖^r))
      (continuous_const.mul ((hm.continuous.mul hd).mul (cont_pow hn.continuous hr)))),
    integral_const_mul] at h
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h

end

-- Heart of the GN argument: the middle word (with last differentiation d_i)
-- can be peeled via IBP and Hölder into three factors, the one of its own
-- order cancelled away, leaving order one below and one above.

lemma diff_mid [Period] [BaseAPI] (i : Fin 4) {f g : ESU → ℝ}
    (hf : Cyc 1 f) (hg : Cyc 1 g) (ed : Ederiv i f = g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : a+b = 2*c)
    (hr : 0 ≤ r) (hp : c*(2+r) = 1) :
    size cylVol c g ^ 2 ≤
      (1+r)*(size cylVol a f * size cylVol b (Ederiv i g)) := by
  have hd : Continuous (Ederiv i g) := cont_word' hg.cm (w := [i]) le_rfl
  have h₁ := size_mul hf.mem (memLp_cylVol hd) ha hb
  let F p := f p * Ederiv i g p
  have hF : Continuous F := hf.cm.continuous.mul hd
  have hG := cont_pow hg.cm.continuous hr
  have h₂ := (size_mul (memLp_cylVol hF) (memLp_cylVol hG)
    (add_nonneg ha hb) (mul_nonneg hc hr)).trans
      (mul_le_mul h₁ (size_pow hg.cm.continuous hc hr) lpNorm_nonneg
        (mul_nonneg lpNorm_nonneg lpNorm_nonneg))
  have m : Continuous (fun p => F p * ‖g p‖ ^ r) := hF.mul hG
  rw [show a+b + c*r = 1 from by rw [he]; linear_combination hp, size, expon_one,
    lpNorm_one_eq_integral_norm (memLp_cylVol (p := 2) m).aestronglyMeasurable] at h₂
  rcases (size_nn cylVol c g).eq_or_lt with hz|hz
  · rw [← hz, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (by positivity) (mul_nonneg lpNorm_nonneg lpNorm_nonneg)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz r)
  rw [← Real.rpow_two, ← Real.rpow_add hz,
    size_pow_mass hg.cm.continuous (by positivity) hp hc,
    per_power i hf hg ed hr, neg_mul, ← mul_neg, mul_assoc (1+r)]
  exact mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans ((norm_integral_le_integral_norm _).trans h₂))
    (by positivity)

/-! ### Discrete log convexity -/

section

variable {k j : ℕ} {A : ℕ → ℝ} {C X Y : ℝ}

-- Compare the sequence to a log-quadratic barrier with lifted end data;
-- a peak of the ratio would violate the recurrence inequality.

lemma chain_le (h0 : ∀ i, 0 ≤ A i) (hC : 1 < C)
    (hx : A 0 ≤ X) (hy : A k ≤ Y)
    (h : ∀ i, i+1 < k → A (i+1)^2 ≤ C*(A i * A (i+2)))
    (hj : j ≤ k) :
    A j ≤ C ^ ((j:ℝ)*(k-j)) * (X ^ (1 - (j:ℝ)/k) * Y ^ ((j:ℝ)/k)) := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · rw [Nat.eq_zero_of_le_zero hj]
    simpa
  have c : 0 < C := zero_lt_one.trans hC
  have tj := ratio hj
  let P (e : ℝ) (i : ℕ) :=
    C ^ ((i:ℝ)*(k-i)) * ((X+e) ^ (1 - (i:ℝ)/k) * (Y+e) ^ ((i:ℝ)/k))
  have hc : Continuous (fun e => P e j) :=
    continuous_const.mul
      (((continuous_const.add continuous_id').rpow_const (fun _ => Or.inr (sub_nonneg.mpr tj.2))).mul
       ((continuous_const.add continuous_id').rpow_const (fun _ => Or.inr tj.1)))
  suffices A j ≤ P 0 j by simpa only [P, add_zero] using this
  apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin] with e he
  have px : 0 < X+e := add_pos_of_nonneg_of_pos ((h0 _).trans hx) he
  have py : 0 < Y+e := add_pos_of_nonneg_of_pos ((h0 _).trans hy) he
  have pp (i) : 0 < P e i := by unfold P; positivity
  have bend (i) : C^2 * (P e i * P e (i+2)) = (P e (i+1))^2 := by
    unfold P
    rw [mul_mul_mul_comm (C ^ ((i:ℝ)*(k-i))), mul_mul_mul_comm ((X+e) ^ (1 - (i:ℝ)/k)),
      ← mul_assoc, ← Real.rpow_two, ← Real.rpow_add c, ← Real.rpow_add c,
      ← Real.rpow_add px, ← Real.rpow_add py,
      mul_pow, mul_pow ((X+e) ^ (1 - (↑(i+1):ℝ)/k))]
    simp only [← Real.rpow_two, ← Real.rpow_mul c.le, ← Real.rpow_mul px.le,
      ← Real.rpow_mul py.le, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring_nf
  obtain ⟨l,hl,max⟩ := (Finset.Iic k).exists_max_image (fun i => A i / P e i)
    ⟨k, Finset.mem_Iic.mpr le_rfl⟩
  rw [Finset.mem_Iic] at hl
  let r := A l / P e l
  suffices r ≤ 1 from (div_le_one (pp j)).mp
    ((max j (Finset.mem_Iic.mpr hj)).trans this)
  by_contra! high
  have lt : P e l < A l := (one_lt_div (pp l)).mp high
  rcases hl.eq_or_lt with rfl | hl
  · apply not_le.mpr lt
    simpa [P, div_self (show (l:ℝ) ≠ 0 from by positivity)] using hy.trans
      (le_add_of_nonneg_right (show 0 < e from he).le)
  obtain _ | i := l
  · apply not_le.mpr lt
    simpa [P] using hx.trans (le_add_of_nonneg_right (show 0 < e from he).le)
  have bd n (hn : n ≤ k) : A n ≤ r * P e n :=
    (div_le_iff₀ (pp n)).mp (max n (Finset.mem_Iic.mpr hn))
  have rp := zero_lt_one.trans high
  have eq : r * P e (i+1) = A (i+1) := div_mul_cancel₀ _ (pp _).ne'
  apply not_lt_of_ge (h i hl)
  calc
    _ ≤ C * ((r * P e i) * (r * P e (i+2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (bd _ (by omega)) (bd _ (by omega)) (h0 _)
        (mul_nonneg rp.le (pp _).le)) c.le
    _ < C^2 * ((r * P e i) * (r * P e (i+2))) := mul_lt_mul_of_pos_right
      (by nlinarith only [hC]) (mul_pos (mul_pos rp (pp _)) (mul_pos rp (pp _)))
    _ = _ := by
      rw [mul_mul_mul_comm r, mul_left_comm, bend, ← sq, ← mul_pow, eq]

end

/-! ### Scalar Gagliardo–Nirenberg -/

-- Vary reciprocal Lebesgue exponent linearly from α/2 (order zero)
-- to 1/2 (order k>0). This allows one interpolation argument to get
-- both integrability gains and derivative gains.

def slope (k : ℕ) (α : ℝ) (i : ℕ) : ℝ :=
  (i/k + α*(1 - i/k))/2

variable {i j k : ℕ} {w : List (Fin 4)} {θ α : ℝ}

lemma get_slope (hj : j ≤ k) (hθ : θ ∈ Icc ((j:ℝ)/k) 1) :
    ∃ α ∈ Icc (0:ℝ) 1, α*(1 - (j:ℝ)/k) = θ - j/k := by
  obtain ⟨_,ht⟩ := ratio hj
  rcases ht.eq_or_lt with he|lt
  · rw [he, le_antisymm hθ.2 (he.ge.trans hθ.1)]
    exact ⟨1, ⟨zero_le_one,le_rfl⟩, by ring⟩
  · exact ⟨_, ⟨div_nonneg (sub_nonneg.mpr hθ.1) (sub_nonneg.mpr ht),
      (div_le_one (sub_pos.mpr lt)).mpr (by linarith only [hθ.2])⟩,
      div_mul_cancel₀ _ (sub_pos.mpr lt).ne'⟩

lemma slope_nn (hα : 0 ≤ α) (hi : i ≤ k) : 0 ≤ slope k α i :=
  div_nonneg (add_nonneg (ratio hi).1 (mul_nonneg hα (sub_nonneg.mpr (ratio hi).2))) zero_le_two

lemma slope_mid (k : ℕ) (α : ℝ) (i) :
    slope k α i + slope k α (i+2) = 2 * slope k α (i+1) := by
  simp only [slope, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

lemma slope_inv (hα : α ∈ Icc (0:ℝ) 1) (hi : i ≤ k) (hp : 1 ≤ i) :
    ∃ r : ℝ, 0 ≤ r ∧ 1+r ≤ 2*k+2 ∧ slope k α i * (2+r) = 1 := by
  have a := sub_nonneg.mpr (ratio hi).2
  have lo : (i:ℝ) / k / 2 ≤ slope k α i :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hα.1 a)) zero_le_two
  have up : slope k α i ≤ 1/2 := by
    unfold slope
    linarith only [mul_le_mul_of_nonneg_right hα.2 a]
  have e : 1 ≤ 2*k*slope k α i :=
    calc
      (1:ℝ) ≤ i := by exact_mod_cast hp
      _ = 2*k*((i:ℝ)/k/2) := by linear_combination -(ratio_mul hi)
      _ ≤ _ := mul_le_mul_of_nonneg_left lo (by positivity)
  have pos : 0 < slope k α i := by
    have hi0 : 0 < i := hp
    have hk0 : 0 < k := hi0.trans_le hi
    exact lt_of_lt_of_le (by positivity) lo
  have r : 2 ≤ 1 / slope k α i := (le_div_iff₀ pos).mpr (by linarith only [up])
  have s := (div_le_iff₀ pos).mpr e
  exact ⟨1 / slope k α i - 2, sub_nonneg.mpr r, by linarith only [s],
    by rw [add_sub_cancel, mul_one_div_cancel pos.ne']⟩

lemma words_nonempty (i : ℕ) : (frameWords i).Nonempty :=
  ⟨[],mem_frameWords.mpr i.zero_le⟩

def gnCost (k : ℕ) : ℝ :=
  (2*k + 2 : ℝ) ^ ((k:ℝ) * k)

lemma gnCost_one (k : ℕ) : 1 ≤ gnCost k :=
  Real.one_le_rpow (by linarith only [show (0:ℝ) ≤ k from by positivity]) (by positivity)

section

variable [Period] {f : ESU → ℝ}

def peak (k : ℕ) (α : ℝ) (f : ESU → ℝ) (i : ℕ) : ℝ :=
  (frameWords i).sup' (words_nonempty i) fun w => size cylVol (slope k α i) (Ederivs w f)

lemma peak_hit (k : ℕ) (α : ℝ) (f : ESU → ℝ) (i) :
    ∃ w : List (Fin 4), w.length ≤ i ∧ peak k α f i = size cylVol (slope k α i) (Ederivs w f) := by
  simp only [← mem_frameWords]
  exact Finset.exists_mem_eq_sup' (words_nonempty i) _

lemma peak_nn (k : ℕ) (α : ℝ) (f : ESU → ℝ) (i) : 0 ≤ peak k α f i := by
  obtain ⟨_,_,e⟩ := peak_hit k α f i
  rw [e]
  exact lpNorm_nonneg

lemma peak_zero (k : ℕ) (α : ℝ) (f : ESU → ℝ) :
    peak k α f 0 = size cylVol (α/2) f := by
  obtain ⟨w,h,e⟩ := peak_hit k α f 0
  simp only [nonpos_iff_eq_zero, List.length_eq_zero_iff] at h
  rw [e, h, show slope k α 0 = α/2 from by simp [slope]]
  rfl

lemma peak_bound (hw : w.length ≤ i) :
    size cylVol (slope k α i) (Ederivs w f) ≤ peak k α f i :=
  Finset.le_sup' (fun w => size cylVol (slope k α i) (Ederivs w f)) (mem_frameWords.mpr hw)

variable [BaseAPI]

lemma Cyc.word_one (hf : Cyc k f) (hw : w.length < k) : Cyc 1 (Ederivs w f) :=
  ⟨hf.per_word hw.le, fun p => (hf.cm p).frDs ESU.isDFrame _ (by
    exact_mod_cast (show 1 + w.length ≤ k from by omega))⟩

lemma peak_step (hf : Cyc k f) (hα : α ∈ Icc (0:ℝ) 1) (hi : i+1 < k) :
    peak k α f (i+1) ^ 2 ≤ (2*k+2 : ℝ) * (peak k α f i * peak k α f (i+2)) := by
  obtain ⟨w,hw,hit⟩ := peak_hit k α f (i+1)
  rw [hit]
  have ha := slope_nn hα.1 (by omega : i ≤ k)
  have hb := slope_nn hα.1 (by omega : i+2 ≤ k)
  have hc := slope_nn hα.1 hi.le
  obtain ⟨r,hr,hr',hp⟩ := slope_inv hα hi.le (by omega)
  cases w with
  | nil =>
    apply (size_mid (cont_word' hf.cm (hw.trans hi.le)) ha hb (slope_mid ..)).trans
    exact (mul_le_mul (peak_bound (w := []) i.zero_le)
      (peak_bound (w := []) (i+2).zero_le) lpNorm_nonneg (peak_nn ..)).trans
      (le_mul_of_one_le_left (mul_nonneg (peak_nn ..) (peak_nn ..))
        (by linarith only [hr,hr']))
  | cons d w =>
    have hl : w.length ≤ i := by simpa using hw
    apply (diff_mid d (hf.word_one (w := w) (by omega))
      (hf.word_one (hw.trans_lt hi)) rfl ha hb hc (slope_mid ..) hr hp).trans
    exact mul_le_mul hr' (mul_le_mul (peak_bound hl)
      (peak_bound (w := d :: d :: w) (by simpa using hw)) lpNorm_nonneg (peak_nn ..))
      (mul_nonneg lpNorm_nonneg lpNorm_nonneg) (by positivity)

lemma peak_interp (hf : Cyc k f) (hα : α ∈ Icc (0:ℝ) 1) (hj : j ≤ k)
    {X D : ℝ} (hX : size cylVol (α/2) f ≤ X)
    (hD : ∀ w : List (Fin 4), w.length ≤ k → lpNorm (Ederivs w f) 2 cylVol ≤ D) :
    peak k α f j ≤ gnCost k * (X ^ (1 - (j:ℝ)/k) * D ^ ((j:ℝ)/k)) := by
  have px := lpNorm_nonneg.trans hX
  have pd := lpNorm_nonneg.trans (hD [] k.zero_le)
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · rw [Nat.eq_zero_of_le_zero hj, peak_zero]
    simpa [gnCost] using hX
  have he : peak k α f k ≤ D := by
    obtain ⟨w,hw,hit⟩ := peak_hit k α f k
    rw [hit, size, slope, div_self (by positivity : (k:ℝ) ≠ 0),
      sub_self, mul_zero, add_zero, expon_half]
    exact hD w hw
  have hc : (1:ℝ) < 2*k+2 := by linarith only [show (0:ℝ) ≤ k from by positivity]
  apply (chain_le (X := X) (peak_nn k α f) hc (by rw [peak_zero]; exact hX) he
    (fun _ => peak_step hf hα) hj).trans
  have hj' : (j:ℝ) ≤ k := by exact_mod_cast hj
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hc.le
    (mul_le_mul hj' (sub_le_self _ (by positivity)) (sub_nonneg.mpr hj') (by positivity)))
    (by positivity)

lemma scalar_gn (hf : Cyc k f) (hj : j ≤ k) (hw : w.length ≤ j)
    (hθ : θ ∈ Icc ((j:ℝ)/k) 1) {B W D : ℝ}
    (hB : size cylVol 0 f ≤ B) (hW : lpNorm f 2 cylVol ≤ W)
    (hD : ∀ w : List (Fin 4), w.length ≤ k → lpNorm (Ederivs w f) 2 cylVol ≤ D) :
    size cylVol (θ/2) (Ederivs w f) ≤ gnCost k *
      (B ^ (1-θ) * W ^ (θ - (j:ℝ)/k) * D ^ ((j:ℝ)/k)) := by
  obtain ⟨α,hα,e⟩ := get_slope hj hθ
  have pb := lpNorm_nonneg.trans hB
  have pw := lpNorm_nonneg.trans hW
  have hX := size_interp hf.cm.continuous (a := 0) (b := 1/2) le_rfl (by norm_num) hα
  rw [zero_mul, zero_add, one_div_mul_eq_div] at hX
  have hW' : size cylVol (1/2) f ≤ W := by rwa [size, expon_half]
  have h := peak_interp hf hα hj (hX.trans
    (mul_le_mul (Real.rpow_le_rpow lpNorm_nonneg hB (sub_nonneg.mpr hα.2))
      (Real.rpow_le_rpow lpNorm_nonneg hW' hα.1)
      (Real.rpow_nonneg lpNorm_nonneg _) (by positivity))) hD
  rw [Real.mul_rpow (Real.rpow_nonneg pb _) (Real.rpow_nonneg pw _),
    ← Real.rpow_mul pb, ← Real.rpow_mul pw, e,
    show (1-α)*(1-(j:ℝ)/k) = 1-θ from by linear_combination -e] at h
  rw [show θ/2 = slope k α j from by rw [slope,e]; ring]
  exact (peak_bound hw).trans h

end

/-! ### Some bookkeeping for powers -/

lemma scale_pair {e X Y : ℝ} (he : 0 < e) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (e*X) ^ (1-θ) * (e*Y) ^ θ = e * (X ^ (1-θ) * Y ^ θ) := by
  rw [Real.mul_rpow he.le hX, Real.mul_rpow he.le hY,
    mul_mul_mul_comm, ← Real.rpow_add he, sub_add_cancel, Real.rpow_one]

lemma scale_three {e X Y Z : ℝ} (he : 0 < e) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    (e*X) ^ (1-θ) * (e*Y) ^ (θ-r) * (e*Z) ^ r =
      e * (X ^ (1-θ) * Y ^ (θ-r) * Z ^ r) := by
  rw [Real.mul_rpow he.le hX, Real.mul_rpow he.le hY, Real.mul_rpow he.le hZ,
    mul_mul_mul_comm (e ^ (1-θ)), ← Real.rpow_add he, mul_mul_mul_comm, ← Real.rpow_add he,
    add_assoc (1-θ), sub_add_cancel, sub_add_cancel, Real.rpow_one]

section
variable {ι : Type} [Fintype ι]

lemma simplex_le {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) (i) : t i ≤ 1 :=
  (Finset.single_le_sum (fun i _ => ht i) (Finset.mem_univ i)).trans hs.le

lemma simplex_raise [Nonempty ι] {n : ι → ℕ} (h : ∑ i, n i ≤ k) :
    ∃ t : ι → ℝ, (∀ i, (n i:ℝ)/k ≤ t i) ∧ ∑ i, t i = 1 := by
  classical
  obtain ⟨p⟩ := ‹Nonempty ι›
  let u (i) := (n i:ℝ)/k
  have a : ∑ i, u i ≤ 1 := by
    simpa [u, Finset.sum_div] using (ratio h).2
  refine ⟨fun i => u i + if i = p then 1 - ∑ j, u j else 0, fun i => ?_, ?_⟩
  · exact le_add_of_nonneg_right (by split <;> [exact sub_nonneg.mpr a; exact le_rfl])
  · simp [Finset.sum_add_distrib]

lemma simplex_pay [DecidableEq ι] {t B D : ι → ℝ}
    (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1)
    (hb : ∀ i, 0 ≤ B i) (hd : ∀ i, 0 ≤ D i) :
    ∏ i, (B i ^ (1 - t i) * D i ^ t i) ≤
      ∑ i, D i * ∏ j ∈ Finset.univ.erase i, B j := by
  have e (i) : 1 - t i = ∑ j ∈ Finset.univ.erase i, t j :=
    (sub_eq_of_eq_add (hs.symm.trans (Finset.sum_erase_add _ t (Finset.mem_univ i)).symm))
  have b (i) : 0 ≤ ∏ j ∈ Finset.univ.erase i, B j := Finset.prod_nonneg fun _ _ => hb _
  let z i := D i * ∏ j ∈ Finset.univ.erase i, B j
  have p (i) : 0 ≤ z i := mul_nonneg (hd _) (b _)
  refine le_trans ?_ (le_trans
    (Real.geom_mean_le_arith_mean_weighted Finset.univ t z (fun _ _ => ht _) hs (fun _ _ => p _))
    (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (p i) (simplex_le ht hs i)))
  apply le_of_eq
  simp_rw [e, Real.rpow_sum_of_nonneg (hb _) (fun _ _ => ht _)]
  rw [Finset.prod_mul_distrib, Finset.prod_comm' (t' := Finset.univ) (s' := Finset.univ.erase),
    mul_comm, ← Finset.prod_mul_distrib]
  · exact Finset.prod_congr rfl fun i _ =>
      (congrArg (_ * ·) (Real.finsetProd_rpow _ _ (fun _ _ => hb _) _)).trans
        (Real.mul_rpow (hd _) (b _)).symm
  · simp [ne_comm]

end

/-! ### Transfer to slabs -/

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [HalfTheory]

def toll (k : ℕ) : ℝ := max (extCost 0) (extCost k)

lemma toll_one (k : ℕ) : 1 ≤ toll k := le_max_of_le_left (extCost_one_le _)
omit [HalfTheory] in
lemma detect_one : 1 ≤ detectCost E := le_max_left ..

variable (E) in
def loss (k : ℕ) : ℝ := detectCost E * gnCost k * toll k

lemma loss_one (k) : 1 ≤ loss E k :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le detect_one (gnCost_one _)) (toll_one _)

namespace Room

variable [BaseAPI] {s : Set ESU} {f : ESU → E} {B : ℝ}
local notation "μ" => volESU.restrict s

omit [BaseAPI] [FiniteDimensional ℝ E] in
lemma b_nn (h : Room E s) (hb : ∀ p ∈ s, ‖f p‖ ≤ B) : 0 ≤ B :=
  (norm_nonneg _).trans (hb _ h.nonempty.choose_spec)

lemma gn (h : Room E s) (hf : ∀ p ∈ s, CmAt ESU k f p)
    (hj : j ≤ k) (hw : w.length ≤ j) (hθ : θ ∈ Icc ((j:ℝ)/k) 1)
    (hb : ∀ p ∈ s, ‖f p‖ ≤ B) :
    size μ (θ/2) (Ederivs w f) ≤ loss E k *
      (B ^ (1-θ) * lpNorm f 2 μ ^ (θ - (j:ℝ)/k) * dNorm k μ f ^ ((j:ℝ)/k)) := by
  obtain ⟨P,g,hg⟩ := h.periodic hf
  have cg : Cyc k g := ⟨hg.per,hg.cm⟩
  have pb := h.b_nn hb
  have t := zero_lt_one.trans_le (toll_one k)
  apply (hg.lp (hw.trans hj) _).trans
  rw [loss, mul_assoc (_ * _), ← scale_three t pb lpNorm_nonneg dNorm_nonneg, mul_assoc]
  apply detect_lp (cg.mem_word (hw.trans hj))
    (one_le_expon (by linarith only [hθ.2]))
  intro L
  rw [← cg.post_word L.val (hw.trans hj)]
  refine scalar_gn (cg.post L.val) hj hw hθ ?_ ?_ ?_
  · apply size_zero (mul_nonneg t.le pb)
    exact Eventually.of_forall fun p => (probe_small L _).trans
      ((hg.sup hb p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) pb))
  · exact (cg.lp_post (probe_small L) (w := []) k.zero_le).trans
      (hg.two.trans (mul_le_mul_of_nonneg_right (le_max_left ..) lpNorm_nonneg))
  · exact fun _ hu => (cg.lp_post (probe_small L) hu).trans ((dNorm_bound hu).trans
      (hg.norm.trans (mul_le_mul_of_nonneg_right (le_max_right ..) dNorm_nonneg)))

lemma product_factor (h : Room E s) (hf : ∀ p ∈ s, CmAt ESU k f p)
    (hw : w.length ≤ k) (hθ : θ ∈ Icc ((w.length:ℝ)/k) 1)
    (hb : ∀ p ∈ s, ‖f p‖ ≤ B) :
    size μ (θ/2) (fun p => ‖Ederivs w f p‖) ≤
      loss E k * (B ^ (1-θ) * dNorm k μ f ^ θ) := by
  have pb := h.b_nn hb
  have hm := (mem_word (q := 2) h.compact hf hw).aestronglyMeasurable
  rw [size, lpNorm_norm hm]
  apply (h.gn hf hw le_rfl hθ hb).trans
  rw [mul_assoc (B ^ _)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (loss_one k))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a := sub_nonneg.mpr hθ.1
  apply (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow lpNorm_nonneg (dNorm_bound (w := []) k.zero_le) a)
    (Real.rpow_nonneg dNorm_nonneg _)).trans
  rw [← Real.rpow_add_of_nonneg dNorm_nonneg a (by positivity), sub_add_cancel]

lemma tame (h : Room E s) {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {f : ι → ESU → E} (hf : ∀ i p, p ∈ s → CmAt ESU k (f i) p)
    {w : ι → List (Fin 4)} (hw : ∑ i, (w i).length ≤ k)
    {B : ι → ℝ} (hb : ∀ i p, p ∈ s → ‖f i p‖ ≤ B i) :
    lpNorm (fun x => ∏ i, ‖Ederivs (w i) (f i) x‖) 2 μ ≤
      loss E k ^ Fintype.card ι * ∑ i, dNorm k μ (f i) * ∏ j ∈ Finset.univ.erase i, B j := by
  have := fin_vol h.compact
  obtain ⟨t,ht,he⟩ := simplex_raise hw
  have nn (i) : 0 ≤ t i := le_trans (by positivity) (ht i)
  have wi (i) : (w i).length ≤ k :=
    (Finset.single_le_sum (fun i _ => (w i).length.zero_le) (Finset.mem_univ i)).trans hw
  have p := (size_prod Finset.univ (a := fun i => t i / 2)
    (fun i => (mem_word h.compact (hf i) (wi i)).norm)
    (fun i => div_nonneg (nn i) zero_le_two)).2
  rw [← Finset.sum_div, he, size, expon_half] at p
  apply p.trans
  apply (Finset.prod_le_prod₀ (fun _ _ => lpNorm_nonneg) (fun i _ =>
    h.product_factor (hf i) (wi i) ⟨ht i,simplex_le nn he i⟩ (hb i))).trans
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  exact mul_le_mul_of_nonneg_left
    (simplex_pay nn he (fun i => h.b_nn (hb i)) (fun _ => dNorm_nonneg))
    (pow_nonneg (zero_le_one.trans (loss_one k)) _)

lemma interp (h : Room E s) (hf : ∀ p ∈ s, CmAt ESU k f p)
    (hj : j ≤ k) {C : ℝ} (hc : (frameWords k).card * loss E k ≤ C) :
    dNorm j μ f ≤ C * lpNorm f 2 μ ^ (1 - (j:ℝ)/k) * dNorm k μ f ^ ((j:ℝ)/k) := by
  obtain ⟨B,hb⟩ := h.compact.exists_bound_of_continuousOn
    (fun p hp => (hf p hp).continuousAt.continuousWithinAt)
  let X := lpNorm f 2 μ ^ (1 - (j:ℝ)/k) * dNorm k μ f ^ ((j:ℝ)/k)
  rw [mul_assoc]
  change dNorm j _ _ ≤ C * X
  have pos : 0 ≤ X :=
    mul_nonneg (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg dNorm_nonneg _)
  have bound w (hw : w ∈ frameWords j) : lpNorm (Ederivs w f) 2 μ ≤ loss E k * X := by
    have b := h.gn hf hj (mem_frameWords.mp hw) ⟨(ratio hj).2,le_rfl⟩ hb
    rwa [size, expon_half, sub_self, Real.rpow_zero, one_mul] at b
  apply (Finset.sum_le_card_nsmul _ _ _ bound).trans
  rw [nsmul_eq_mul, ← mul_assoc]
  have sub : frameWords j ⊆ frameWords k := fun _ hw =>
    mem_frameWords.mpr ((mem_frameWords.mp hw).trans hj)
  exact mul_le_mul_of_nonneg_right (le_trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sub))
      (zero_le_one.trans (loss_one k))) hc) pos

lemma estimates (h : Room E s) {N : ℕ} {C : ℝ}
    (cg : loss E k ≤ C)
    (ct : loss E k ^ N ≤ C)
    (ci : (frameWords k).card * loss E k ≤ C)
    (cs : 16 * (3^k * extCost k) ≤ C)
    (cm : detectCost E * (3^k * extCost k) ≤ C) :
    SlabEstimates E k N C s μ where
  fits hf _ hw := mem_word h.compact hf hw
  memLp hf _ hw := mem_word h.compact hf hw
  sup hf _ hw _ hx := by
    obtain ⟨P,g,hg⟩ := h.periodic hf
    have m := hg.point (le_trans (Nat.le_add_right _ _) hw) hx
    obtain ⟨p,he⟩ := m
    rw [he]
    apply (Cyc.sup ⟨hg.per,hg.cm⟩ hg.norm hw p).trans
    rw [← mul_assoc ((3:ℝ) ^ k), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right cs dNorm_nonneg
  interp hf _ hj := h.interp hf hj ci
  mixed {f} hf _ hw := by
    obtain ⟨P,g,hg⟩ := h.periodic hf
    apply ((hg.lp hw 2).trans (Cyc.mixed ⟨hg.per,hg.cm⟩ hg.norm hg.time hw)).trans
    have a : 0 < (3^k * extCost k) := mul_pos (by positivity) (zero_lt_one.trans_le (extCost_one_le _))
    have t : 0 ≤ dTimeNorm k μ f := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
    rw [← mul_assoc ((3:ℝ)^k), ← mul_assoc ((3:ℝ)^k), scale_pair a dNorm_nonneg t,
      ← mul_assoc, mul_assoc C]
    exact mul_le_mul_of_nonneg_right cm
      (mul_nonneg (Real.rpow_nonneg dNorm_nonneg _) (Real.rpow_nonneg t _))
  gn hf _ _ hw hj _ hb θ hθ p hp := by
    have e : p = expon (θ/2) := by rw [expon, ← hp, inv_inv]
    rw [e, mul_assoc C, mul_assoc C]
    apply (h.gn hf hj hw hθ hb).trans
    exact mul_le_mul_of_nonneg_right cg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (h.b_nn hb) _) (Real.rpow_nonneg lpNorm_nonneg _))
      (Real.rpow_nonneg dNorm_nonneg _))
  tame hN _ hf _ hw _ hb := by
    apply (h.tame hf hw hb).trans
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (loss_one k) hN).trans ct)
      (Finset.sum_nonneg fun _ _ => mul_nonneg dNorm_nonneg
        (Finset.prod_nonneg fun i _ => h.b_nn (hb i)))

lemma exists_uniform (k N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s, Room E s → SlabEstimates E k N C s (volESU.restrict s) := by
  have aux (a b c d e : ℝ) :
      ∃ C : ℝ, 1 ≤ C ∧ a ≤ C ∧ b ≤ C ∧ c ≤ C ∧ d ≤ C ∧ e ≤ C := by
    exact ⟨max 1 (max (max a b) (max c (max d e))), by simp⟩
  obtain ⟨C,h1,hg,ht,hi,hs,hm⟩ := aux (loss E k) (loss E k ^ N)
    ((frameWords k).card * loss E k)
    (16 * (3^k * extCost k)) (detectCost E * (3^k * extCost k))
  exact ⟨C,h1,fun _ h => estimates h hg ht hi hs hm⟩

end Room

end Local

theorem localPWAPI [BaseAPI] [HalfTheory] : LocalPWAPI where
  twinCore := Local.twinCore
  pwCore := Local.pwCore
  slabEstimates E _ _ _ k N := by
    obtain ⟨C,hc,h⟩ := Local.Room.exists_uniform (E := E) k N
    exact ⟨C,hc,fun hab => ⟨h _ (Local.room_iSlab hab),
      h _ (Local.room_slab hab), h _ (Local.room_d hab)⟩⟩
  coeff_div_pw := Local.coeff_pw

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.localPWAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
