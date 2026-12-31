module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.HomTransCompensate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonRMicroCapsLocalPW
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomTrans
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereAreaStereo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFrameLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.HomTransSpectral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.HomWrap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyHalfCriterion

/-!
# Physical estimates and transmission of lag kernels

Conclusion on the analytic side of ADS.
This file proves the compensated derivative limit, higher derivative
bounds for piecewise smooth inputs (including L² gain through slab
tops), finite speed and transmission up to the wall.
Finally we assemble physical and spectral estimates of the
`LagAnalysis` contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open Set Filter MeasureTheory
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {P E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-!
## Lag operators on physical fields

Linear extension, continuity and first derivative on piecewise smooth
fields. The latter step passes to the limit in the compensated formula:
we have dominated convergence locally uniformly after compensation,
since the sample points in the integrals miss the wall almost everywhere.

-/

section

/-! ## Physical operator -/

section Extend

variable {X : Type} [MeasurableSpace X] (μ : Measure X)

theorem exists_integrate :
    ∃ T : (X → F) →ₗ[ℝ] F, ∀ {f}, Integrable f μ → T f = ∫ x, f x ∂μ := by
  let S : Submodule ℝ (X → F) :=
    { carrier := {f | Integrable f μ}
      zero_mem' := integrable_zero ..
      add_mem' := Integrable.add
      smul_mem' := fun c _ hf => Integrable.smul c hf }
  let A : S →ₗ[ℝ] F :=
    { toFun := fun f => ∫ x, f.val x ∂μ
      map_add' := fun f g => integral_add f.property g.property
      map_smul' := fun c f => integral_smul c f.val }
  obtain ⟨T, hT⟩ := A.exists_extend
  exact ⟨T, fun {f} hf => DFunLike.congr_fun hT ⟨f, hf⟩⟩

def integrate : (X → F) →ₗ[ℝ] F := (exists_integrate μ).choose

theorem integrate_eq {f : X → F} (hf : Integrable f μ) :
    integrate μ f = ∫ x, f x ∂μ := (exists_integrate μ).choose_spec hf

theorem integrate_congr {f g : X → F} (h : f =ᵐ[μ] g) :
    integrate μ f = integrate μ g := by
  have he : f - g =ᵐ[μ] 0 := h.mono fun _ hx => sub_eq_zero.mpr hx
  rw [← sub_eq_zero, ← map_sub, integrate_eq μ ((integrable_congr he).mpr (integrable_zero ..)),
    integral_congr_ae he]
  exact integral_zero _ _

end Extend

def physical (L : Lag E F) : PhysicalOp E F where
  toFun f p := integrate boxVol (L.integrand f p)
  map_add' f g := funext fun p => by
    have h : L.integrand (f+g) p = L.integrand f p + L.integrand g p :=
      funext fun z => map_add (L.amp p.2 z.1 z.2) _ _
    rw [h, map_add]; rfl
  map_smul' a f := funext fun p => by
    have h : L.integrand (a • f) p = a • L.integrand f p :=
      funext fun z => map_smul (L.amp p.2 z.1 z.2) _ _
    rw [h, map_smul]; rfl

variable {L : Lag E F} {f : ESU → E}

theorem physical_apply (p) :
    L.physical f p = integrate boxVol (L.integrand f p) := rfl

theorem Valid.physical_eq (h : L.Valid) (hf : Tame f) : L.physical f = L.act f :=
  funext fun p => (integrate_eq _ (h.integrable hf p)).trans (h.act_integral hf p).symm

theorem ae_sample {l : ℝ} (hl : l ≠ 0) (q : S3) {R : S3 → Prop}
    (h : ∀ᵐ r ∂area3, R r) :
    ∀ᵐ v, R (sample q l v) := by
  have ha := (sph.mp_stereo_symm true).quasiMeasurePreserving.ae
    ((S3.area_mp_mul_right q).quasiMeasurePreserving.ae h)
  have hm := (((sph.contDiff_factor (n := 3) 0).continuous.pow 3).measurable.ennreal_ofReal)
  have hb : ∀ᵐ v, R ((sph.stereo true).symm v * q) := by
    filter_upwards [(ae_withDensity_iff hm).mp ha] with v hv
    exact hv (ENNReal.ofReal_pos.mpr (pow_pos (sph.factor_pos v) _)).ne'
  exact (volume.quasiMeasurePreserving_smul (neg_ne_zero.mpr hl)).ae
    ((volume.quasiMeasurePreserving_smul (show (1/2 : ℝ) ≠ 0 by norm_num)).ae hb)

section
theorem ae_spot {l} (hl : 0 < l) (q) :
    ∀ᵐ v ∂vVol, S3.z (spot q l v) ≠ 0 := by
  have hw : ∀ᵐ q ∂area3, S3.z q ≠ 0 := by simpa [ae_iff] using SlabLaw.area_wall
  exact ae_vVol.mpr ⟨ae_restrict_of_ae (ae_sample hl.ne' q hw),
    Measure.ae_smul_measure hw _⟩

theorem ae_look (p : ESU) :
    ∀ᵐ z ∂boxVol, ESU.z (look p z.1 z.2) ≠ 0 := by
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr
    (ae_lVol.mono fun l hl => ae_spot hl.1 p.2)
  exact ((continuous_z.comp
    (continuous_spot continuous_const continuous_fst continuous_snd)).isOpen_preimage _
      isClosed_singleton.isOpen_compl).measurableSet

theorem physical_memory {g : ESU → E} {p}
    (h : EqOn f g (splitSlab (Icc (p.1 - 1/2) p.1))) :
    L.physical f p = L.physical g p := by
  apply integrate_congr
  filter_upwards [ae_box, ae_look p] with z hz hy
  have ht : p.1 - z.1 ∈ Icc (p.1 - 1/2) p.1 :=
    ⟨sub_le_sub_left hz.1.2 _, sub_le_self _ hz.1.1⟩
  exact congrArg (L.amp p.2 z.1 z.2) (h ⟨ht, hy⟩)
end

def free : Set ESU := {p | ESU.z p ≠ 0}

theorem open_free : IsOpen free :=
  (ESU.cm_z (k := ∞)).continuous.isOpen_preimage _ isClosed_singleton.isOpen_compl

def off (f : ESU → E) : ESU → E := free.indicator f

omit [NormedSpace ℝ E] in
theorem off_eq {p} (hp : ESU.z p ≠ 0) : off f p = f p :=
  indicator_of_mem (s := free) hp f

omit [NormedSpace ℝ E] in
theorem off_wall {p} (hp : ESU.z p = 0) : off f p = 0 :=
  indicator_of_notMem (s := free) (not_not.mpr hp) f

theorem physical_off : L.physical (off f) = L.physical f :=
  funext fun _ => physical_memory (fun _ hp => off_eq hp.2)

private theorem clm {X : Type} {l : Filter X}
    {A : X → E →L[ℝ] F} {g : X → E} {a b}
    (ha : Tendsto A l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => A x (g x)) l (𝓝 (a b)) :=
  (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (ha.prodMk_nhds hg)

omit [NormedSpace ℝ F] in
private theorem stable {s : Set ESU} (hs : IsOpen s)
    {G : ℝ → ESU → F} {g : ESU → F}
    (h : ∀ p ∈ s, Tendsto (Function.uncurry G) (𝓝[>] 0 ×ˢ 𝓝 p) (𝓝 (g p))) :
    (∀ p ∈ s, ContinuousAt g p) ∧ TendstoLocallyUniformlyOn G g (𝓝[>] 0) s := by
  have hc p (hp : p ∈ s) : ContinuousAt g p := by
    intro S hS
    obtain ⟨K, hK, hc, hsub⟩ := exists_mem_nhds_isClosed_subset hS
    obtain ⟨u, hu, v, hv, he⟩ := mem_prod_iff.mp (h p hp hK)
    change g ⁻¹' S ∈ 𝓝 p
    filter_upwards [hv, hs.mem_nhds hp] with y hy hy'
    have ht := (h y hy').comp (tendsto_id.prodMk tendsto_const_nhds)
    exact hsub (hc.mem_of_tendsto ht (mem_of_superset hu (fun _ ha => he ⟨ha, hy⟩)))
  refine ⟨hc, hs.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun p hp => ?_⟩
  exact (((hc p hp).tendsto.comp tendsto_snd).prodMk_nhds (h p hp)).mono_right
    (nhds_le_uniformity _)

variable [LocalPWAPI]

theorem clear (hf : PW univ f) : Clear f :=
  fun _ hp => hf.cmAt ⟨by rw [interior_univ]; trivial, hp⟩

theorem mask_limit (hf : PW univ f) {p} (hp : ESU.z p ≠ 0) :
    Tendsto (fun s : ℝ × ESU => masked s.1 f s.2)
      (𝓝[>] 0 ×ˢ 𝓝 p) (𝓝 (f p)) := by
  apply (((clear hf hp).continuousAt.tendsto).comp tendsto_snd).congr'
  have ha : Tendsto Prod.fst (𝓝[>] 0 ×ˢ 𝓝 p) (𝓝 (0 : ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hb := ((ESU.cm_z (k := ∞) p).continuousAt.abs.tendsto).comp
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
  filter_upwards [ha.eventually_lt hb (abs_pos.mpr hp),
    tendsto_fst.eventually self_mem_nhdsWithin] with s hs hs'
  rw [masked, hide.one hs' hs.le, one_smul]
  rfl

theorem tame_off (hf : PW univ f) : Tame (off f) := by
  constructor
  · refine stronglyMeasurable_of_tendsto (𝓝[>] 0)
      (fun ε => ((clear hf).tame ε).meas) (tendsto_pi_nhds.mpr fun p => ?_)
    by_cases hp : ESU.z p = 0
    · rw [off_wall hp]
      exact tendsto_const_nhds.congr (fun ε =>
        (Clear.masked_wall hp ε).self_of_nhds.symm)
    · rw [off_eq hp]
      have ht := (mask_limit hf hp).comp (tendsto_id.prodMk tendsto_const_nhds)
      exact ht
  · intro K hK
    obtain ⟨a, b, h⟩ := hf
    have hz := (ESU.cm_z (k := ∞)).continuous
    have ha : IsCompact (a '' (K ∩ {p | 0 ≤ ESU.z p})) :=
      (hK.inter_right (isClosed_le continuous_const hz)).image_of_continuousOn
        fun _ hp => (h.plus_cm _ ⟨trivial, hp.2⟩).continuousAt.continuousWithinAt
    have hb : IsCompact (b '' (K ∩ {p | ESU.z p ≤ 0})) :=
      (hK.inter_right (isClosed_le hz continuous_const)).image_of_continuousOn
        fun _ hp => (h.minus_cm _ ⟨trivial, hp.2⟩).continuousAt.continuousWithinAt
    refine ⟨_, (ha.union hb).insert 0, fun p hp => ?_⟩
    rcases lt_trichotomy 0 (ESU.z p) with hp'|hp'|hp'
    · rw [off_eq hp'.ne', h.plus ⟨trivial, hp'⟩]
      exact Or.inr (Or.inl ⟨p, ⟨hp, hp'.le⟩, rfl⟩)
    · exact Or.inl (off_wall hp'.symm)
    · rw [off_eq hp'.ne, h.minus ⟨trivial, hp'⟩]
      exact Or.inr (Or.inr ⟨p, ⟨hp, hp'.le⟩, rfl⟩)

namespace Valid

theorem physical_eq_off (h : L.Valid) (hf : PW univ f) :
    L.physical f = L.act (off f) :=
  physical_off.symm.trans (h.physical_eq (tame_off hf))

theorem physical_shift (h : L.Valid) (hf : PW univ f) (s p) :
    L.physical (fun x => f (ESU.shift s x)) p = L.physical f (ESU.shift s p) := by
  have he : off (fun x => f (ESU.shift s x)) = fun x => off f (ESU.shift s x) := by
    funext x
    by_cases hx : ESU.z x = 0
    · rw [off_wall hx, off_wall (show ESU.z (ESU.shift s x) = 0 from hx)]
    · rw [off_eq hx, off_eq (show ESU.z (ESU.shift s x) ≠ 0 from hx)]
  rw [← physical_off, he, h.physical_eq ((tame_off hf).comp (continuous_shift s)),
    h.physical_eq_off hf]
  exact (h.shift_act (tame_off hf) s p).symm

theorem tendsto_mask (h : L.Valid) (hf : PW univ f) (p) :
    Tendsto (fun s : ℝ × ESU => L.act (masked s.1 f) s.2)
      (𝓝[>] 0 ×ˢ 𝓝 p) (𝓝 (L.physical f p)) := by
  obtain ⟨K, hK, hKp⟩ := exists_compact_mem_nhds p
  obtain ⟨C, hC⟩ := (h.tame_joint (tame_off hf)).bound (hK.prod isCompact_box)
  rw [h.physical_eq_off hf, h.act_integral (tame_off hf)]
  simp only [fun ε => h.act_integral ((clear hf).tame ε)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (.of_forall fun s => (h.integrable ((clear hf).tame _) _).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [tendsto_snd hKp] with s hs
    filter_upwards [ae_look s.2, ae_box] with z hz hb
    refine le_trans ?_ (hC (s.2, z) ⟨hs, hb⟩)
    simp only [integrand, masked, map_smul, norm_smul, off_eq hz]
    obtain ⟨ha, hb⟩ := hide.bound s.1 (ESU.z (look s.2 z.1 z.2))
    rw [Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  · filter_upwards [ae_look p] with z hz
    have ht : Tendsto (fun s : ℝ × ESU => (s.1, look s.2 z.1 z.2))
        (𝓝[>] 0 ×ˢ 𝓝 p) (𝓝[>] 0 ×ˢ 𝓝 (look p z.1 z.2)) :=
      tendsto_fst.prodMk ((continuous_look continuous_id continuous_const continuous_const)
        |>.continuousAt.tendsto.comp tendsto_snd)
    have hw := (mask_limit hf hz).comp ht
    unfold integrand
    rw [off_eq hz]
    exact clm (((h.continuous_amp continuous_snd continuous_const continuous_const)
      |>.continuousAt.tendsto).comp tendsto_snd) hw

theorem continuous (h : L.Valid) (hf : PW univ f) : Continuous (L.physical f) :=
  continuous_iff_continuousAt.mpr fun p =>
    (stable (G := fun ε => L.act (masked ε f)) isOpen_univ
      (fun p _ => h.tendsto_mask hf p)).1 p trivial

theorem tendsto_value (h : L.Valid) (hf : PW univ f) (p) :
    Tendsto (fun ε => L.act (masked ε f) p) (𝓝[>] 0) (𝓝 (L.physical f p)) := by
  have ht := (h.tendsto_mask hf p).comp (tendsto_id.prodMk tendsto_const_nhds)
  exact ht

/-! ## First derivative through the jump -/

variable [LagChartAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem expansion (h : L.Valid) (i) :
    ∃ (K : Lag E F) (R : Fin 4 → Lag E F) (A : S3 → E →L[ℝ] F),
      K.Valid ∧ (∀ j, (R j).Valid) ∧ Cm S3 ∞ A ∧ ∀ {f}, PW univ f →
        TendstoLocallyUniformlyOn (fun ε => Ederiv i (L.act (masked ε f)))
          (fun p => K.physical f p + (∑ j, (R j).physical (Ederiv j f) p) + A p.2 (f p))
          (𝓝[>] 0) free := by
  obtain ⟨K, R, A, hK, hR, hA, he⟩ := h.compensate i
  refine ⟨K, R, A, hK, hR, hA, fun {f} hf => (stable open_free ?_).2⟩
  intro p hp
  refine (((hK.tendsto_mask hf p).add (tendsto_finsetSum _ fun j _ =>
    (hR j).tendsto_mask (hf.ed isOpen_univ j) p)).add
    (clm ((hA.continuous.comp continuous_snd).continuousAt.tendsto.comp tendsto_snd)
      (mask_limit hf hp))).congr' ?_
  filter_upwards [tendsto_fst.eventually he] with s hs
  exact (hs (clear hf) s.2).symm

private theorem limit (h : L.Valid) (hf : PW univ f) {p} (hp : p ∈ free) :
    CmAt ESU 1 (L.physical f) p ∧
    ∀ i, Tendsto (fun ε => Ederiv i (L.act (masked ε f)) p) (𝓝[>] 0)
      (𝓝 (Ederiv i (L.physical f) p)) := by
  have he (i) : ∃ g, TendstoLocallyUniformlyOn (fun ε => Ederiv i (L.act (masked ε f)))
      g (𝓝[>] 0) free := by
    obtain ⟨_, _, _, _, _, _, he⟩ := h.expansion i
    exact ⟨_, he hf⟩
  choose g hg using he
  obtain ⟨hm, hd⟩ := ESU.isDFrame.cmAt_limit open_free
    (.of_forall fun ε x _ => (h.cm_act ((clear hf).cm_masked ε) x).of_le (by simp))
    (fun x _ => h.tendsto_value hf x) hg p hp
  refine ⟨hm, fun i => ?_⟩
  change ∀ i, Ederiv i _ _ = _ at hd
  rw [hd]
  exact (hg i).tendsto_at hp

theorem regular (h : L.Valid) (hf : PW univ f) {p} (hp : p ∈ free) :
    CmAt ESU 1 (L.physical f) p :=
  (h.limit hf hp).1

theorem tendsto_derivative (h : L.Valid) (hf : PW univ f) {p} (hp : p ∈ free) (i) :
    Tendsto (fun ε => Ederiv i (L.act (masked ε f)) p) (𝓝[>] 0)
      (𝓝 (Ederiv i (L.physical f) p)) :=
  (h.limit hf hp).2 i

theorem derivative (h : L.Valid) (i) :
    ∃ (K : Lag E F) (R : Fin 4 → Lag E F) (A : S3 → E →L[ℝ] F),
      K.Valid ∧ (∀ j, (R j).Valid) ∧ Cm S3 ∞ A ∧
      ∀ {f}, PW univ f → ∀ p ∈ free,
        Ederiv i (L.physical f) p =
          K.physical f p + (∑ j, (R j).physical (Ederiv j f) p) + A p.2 (f p) := by
  obtain ⟨K, R, A, hK, hR, hA, he⟩ := h.expansion i
  exact ⟨K, R, A, hK, hR, hA, fun hf _ hp =>
    tendsto_nhds_unique (h.tendsto_derivative hf hp i) ((he hf).tendsto_at hp)⟩

theorem derivative_time (h : L.Valid) (hf : PW univ f) {p} (hp : p ∈ free) :
    Ederiv 0 (L.physical f) p = L.physical (Ederiv 0 f) p :=
  tendsto_nhds_unique (h.tendsto_derivative hf hp 0)
    ((h.tendsto_value (hf.ed isOpen_univ 0) p).congr fun ε =>
      (h.masked_time (clear hf) ε p).symm)

end Valid
end

/-!
## Higher derivatives

Iterate the differentiation formula through higher orders. Each term
is a lag integral (with a possibly different kernel) acting on up to
the same number of derivatives on the input, or a multiplication on
strictly fewer. Gives smoothness off the wall. Also allows for higher
order estimates by looking at individual terms.

-/

section

inductive Form (k : ℕ) : ((ESU → E) → ESU → F) → Prop
  | lag {L : Lag E F} (h : L.Valid) {w : List (Fin 4)} (hw : w.length ≤ k) :
      Form k (fun f => L.physical (Ederivs w f))
  | point {A : S3 → E →L[ℝ] F} (h : Cm S3 ∞ A)
      {w : List (Fin 4)} (hw : w.length < k) :
      Form k (fun f p => A p.2 (Ederivs w f p))
  | add {G H} (hg : Form k G) (hh : Form k H) : Form k (fun f => G f + H f)
  | congr {G H} (hg : Form k G)
      (he : ∀ {f}, PW univ f → ∀ p ∈ free, H f p = G f p) : Form k H

namespace Form

variable {k : ℕ} {G : (ESU → E) → ESU → F} {f : ESU → E}

theorem plus_sum {ι : Type} {H : ι → (ESU → E) → ESU → F}
    (h : Form k G) (hh : ∀ i, Form k (H i)) (s : Finset ι) :
    Form k (fun f p => G f p + ∑ i ∈ s, H i f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    apply ((hh i).add ih).congr
    intro f _ p _
    rw [Finset.sum_insert hi, add_left_comm]
    rfl

theorem mono {k'} (hg : Form k G) (h : k ≤ k') : Form k' G := by
  induction hg with
  | lag ha hw => exact lag ha (hw.trans h)
  | point ha hw => exact point ha (hw.trans_le h)
  | add _ _ ig ih => exact add ig ih
  | congr _ he ig => exact congr ig he

theorem lift {A : S3 → F} (h : Cm S3 ∞ A) :
    Cm ESU ∞ (fun p => A p.2) := h.comp (cd_snd S3.reg)

theorem lift_derivative {A : S3 → F} (h : Cm S3 ∞ A) (i) :
    ∃ B, Cm S3 ∞ B ∧ ∀ p : ESU, B p.2 = Ederiv i (fun p => A p.2) p := by
  refine ⟨fun q => Ederiv i (fun p => A p.2) (0, q), fun q =>
    (((lift h).Ederiv i) _).slice_right S3.reg, ?_⟩
  rintro ⟨t, q⟩
  simpa [ESU.shift] using Ederiv_shift t i (fun p => A p.2) (0, q)

variable [LocalPWAPI] [LagChartAPI]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem regular (h : Form k G) (hf : PW univ f) {p} (hp : p ∈ free) :
    CmAt ESU 1 (G f) p := by
  induction h with
  | lag h _ => exact h.regular (hf.eds isOpen_univ _) hp
  | point h _ =>
    exact ((lift h p).clm_apply ((clear hf hp).Ederivs _)).of_le (by simp)
  | add _ _ ig ih => exact ig.add ih
  | congr _ he ig =>
    exact ig.congr_of_eventuallyEq
      (mem_of_superset (open_free.mem_nhds hp) (he hf))

theorem step (h : Form k G) (i) : Form (k+1) (fun f => Ederiv i (G f)) := by
  induction h with
  | @lag L h w hw =>
    obtain ⟨K, R, A, hK, hR, hA, he⟩ := h.derivative i
    have hs j : Form (k+1) (fun f => (R j).physical (Ederivs (j::w) f)) :=
      lag (hR j) (by simpa)
    exact (((lag hK (Nat.le_succ_of_le hw)).plus_sum hs Finset.univ).add
      (point hA (Nat.lt_succ_of_le hw))).congr (fun hf => he (hf.eds isOpen_univ w))
  | @point A h w hw =>
    obtain ⟨B, hB, he⟩ := lift_derivative h i
    apply ((point hB (Nat.lt_succ_of_lt hw)).add
      (point h (w := i::w) (by simpa))).congr
    intro f hf p hp
    rw [Pi.add_apply, he]
    exact frD_clm_apply _ ((lift h p).of_le (by simp))
      (((clear hf hp).Ederivs w).of_le (by simp)) i
  | add hg hh ig ih =>
    exact (ig.add ih).congr fun hf _ hp =>
      frD_add _ (hg.regular hf hp) (hh.regular hf hp) i
  | congr _ he ig =>
    exact ig.congr fun hf _ hp =>
      frD_congr _ _ (mem_of_superset (open_free.mem_nhds hp) (he hf))

theorem clear_result (h : Form k G) (hf : PW univ f) : Clear (G f) := by
  intro p hp
  refine cmAt_infty.mpr fun n => ?_
  induction n generalizing k G with
  | zero => exact (h.regular hf hp).of_le (by simp)
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ESU.isDFrame.cmAt_succ (h.regular hf hp) fun i => ih (h.step i)

theorem derivatives {L : Lag E F} (h : L.Valid) (w : List (Fin 4)) :
    Form w.length (fun f => Ederivs w (L.physical f)) := by
  induction w with
  | nil => exact lag h (w := []) le_rfl
  | cons i w ih => exact ih.step i

omit [LagChartAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem bounded (h : Form k G) (hf : PW univ f) {K : Set ESU} (hK : IsCompact K) :
    ∃ C, ∀ p ∈ K, p ∈ free → ‖G f p‖ ≤ C := by
  induction h with
  | @lag L h w _ =>
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (h.continuous (hf.eds isOpen_univ w)).continuousOn
    exact ⟨C, fun p hp _ => hC p hp⟩
  | @point A h w _ =>
    obtain ⟨C, hC⟩ := ((Tame.of_continuous (lift h).continuous).clm_apply
      (tame_off (hf.eds isOpen_univ w))).bound hK
    exact ⟨C, fun p hp hp' => by simpa only [off_eq hp'] using hC p hp⟩
  | add _ _ ig ih =>
    obtain ⟨_, ig⟩ := ig
    obtain ⟨_, ih⟩ := ih
    exact ⟨_, fun p hp hp' => (norm_add_le ..).trans
      (add_le_add (ig p hp hp') (ih p hp hp'))⟩
  | congr _ he ig =>
    obtain ⟨C, ig⟩ := ig
    exact ⟨C, fun p hp hp' => by rw [he hf p hp']; exact ig p hp hp'⟩

end Form

/-! ## A Gronwall-type bound -/

structure Envelope (k : ℕ) (f : ESU → E) (p : ESU) (A : ℝ) (B : ℝ → ℝ) : Prop where
  free : p ∈ Lag.free
  nonneg : 0 ≤ A
  integrable : IntegrableOn B (lagPast p)
  low (w : List (Fin 4)) : w.length < k →
    ∀ x ∈ splitSlab (lagPast p), ‖Ederivs w f x‖ ≤ A
  high (w : List (Fin 4)) : w.length = k →
    ∀ x ∈ splitSlab (lagPast p), ‖Ederivs w f x‖ ≤ B x.1

namespace Envelope

variable {k : ℕ} {f : ESU → E} {p : ESU} {A : ℝ} {B : ℝ → ℝ}
  (h : Envelope k f p A B)
include h

theorem B_nonneg (t) (ht : t ∈ lagPast p) : 0 ≤ B t :=
  (norm_nonneg _).trans
    (h.high (List.replicate k 0) (by simp) (t, p.2) ⟨ht, h.free⟩)

theorem push : A ≤ A + ∫ t in lagPast p, B t :=
  le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Icc h.B_nonneg)

theorem pointwise {w : List (Fin 4)} (hw : w.length ≤ k)
    {x} (hx : x ∈ splitSlab (lagPast p)) :
    ‖Ederivs w f x‖ ≤ A + B x.1 := by
  rcases hw.lt_or_eq with hw|hw
  · exact (h.low w hw x hx).trans (le_add_of_nonneg_right (h.B_nonneg _ hx.1))
  · exact (h.high w hw x hx).trans (le_add_of_nonneg_left h.nonneg)

theorem mass : Integrable (fun l => A + B (p.1 - l)) lVol ∧
    (∫ l, A + B (p.1 - l) ∂lVol) ≤ A + ∫ t in lagPast p, B t := by
  let g (t : ℝ) := A + B t
  have : IsFiniteMeasure (volume.restrict (lagPast p)) := by unfold lagPast; infer_instance
  have hi : IntegrableOn g (lagPast p) := (integrable_const _).add h.integrable
  have hh : (0:ℝ) ≤ 1/2 := by norm_num
  have hp : p.1 - 1/2 ≤ p.1 := sub_le_self _ hh
  have hs : Ioc (p.1 - 1/2) p.1 ⊆ lagPast p :=
    fun _ ht => ⟨(sub_le_sub_left (by norm_num) _).trans ht.1.le, ht.2⟩
  constructor
  · have ha := (((intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mpr
      (hi.mono_set hs)).comp_sub_left p.1).symm
    rw [sub_self, sub_sub_cancel, intervalIntegrable_iff_integrableOn_Ioc_of_le hh] at ha
    exact ha
  · change (∫ l in Ioc 0 (1/2), g (p.1 - l)) ≤ _
    rw [← intervalIntegral.integral_of_le hh, intervalIntegral.integral_comp_sub_left,
      sub_zero, intervalIntegral.integral_of_le hp]
    refine (setIntegral_mono_set hi ?_ (.of_forall hs)).trans ?_
    · exact (ae_restrict_mem measurableSet_Icc).mono fun _ ht =>
        add_nonneg h.nonneg (h.B_nonneg _ ht)
    · dsimp only [g]
      rw [integral_add (integrable_const _) h.integrable,
        setIntegral_const]
      simp [lagPast, Real.volume_real_Icc]

end Envelope

variable [LocalPWAPI]

theorem Form.envelope {k} {G : (ESU → E) → ESU → F} (h : Form k G) :
    ∃ C : ℝ, ∀ {f}, PW univ f → ∀ {p A B}, Envelope k f p A B →
      ‖G f p‖ ≤ C * (A + ∫ t in lagPast p, B t) := by
  induction h with
  | @lag L h w hw =>
    obtain ⟨C, hC, hC'⟩ := h.exists_bound
    refine ⟨C * vVol.real univ, ?_⟩
    intro f hf p A B hb
    have hd := hf.eds isOpen_univ w
    beta_reduce
    rw [h.physical_eq_off hd, h.act_integral (tame_off hd)]
    refine (norm_integral_le_of_norm_le ((hb.mass.1.comp_fst vVol).const_mul C) ?_).trans ?_
    · filter_upwards [ae_box, ae_look p] with z hz hy
      rw [integrand, off_eq hy]
      exact (ContinuousLinearMap.le_opNorm ..).trans
        (mul_le_mul (hC' p.2 z hz) (hb.pointwise hw
          ⟨⟨sub_le_sub_left (hz.1.2.trans (by norm_num)) _, sub_le_self _ hz.1.1⟩, hy⟩)
          (norm_nonneg _) hC)
    · rw [integral_const_mul, integral_fun_fst (fun l => A + B (p.1-l)), smul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hb.mass.2 (by positivity)
  | @point P h w hw =>
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
    refine ⟨C, ?_⟩
    intro f _ p A B hb
    have hn := hC p.2 trivial
    have hl := hb.low w hw p ⟨⟨sub_le_self _ (by norm_num), le_rfl⟩, hb.free⟩
    exact (ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul hn (hl.trans hb.push) (norm_nonneg _) ((norm_nonneg _).trans hn))
  | add _ _ ig ih =>
    obtain ⟨C, ig⟩ := ig
    obtain ⟨D, ih⟩ := ih
    refine ⟨C+D, ?_⟩
    intro f hf p A B hb
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add (ig hf hb) (ih hf hb))
  | congr _ he ig =>
    obtain ⟨C, ig⟩ := ig
    refine ⟨C, ?_⟩
    intro f hf p A B hb
    rw [he hf p hb.free]
    exact ig hf hb

theorem Valid.envelope [LagChartAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L : Lag E F} (h : L.Valid) (k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f}, PW univ f → ∀ {p A B}, Envelope k f p A B →
      ∀ w : List (Fin 4), w.length = k →
        ‖Ederivs w (L.physical f) p‖ ≤ C * (A + ∫ t in lagPast p, B t) := by
  choose C hC using fun w : List.Vector (Fin 4) k =>
    ((Form.derivatives h w.val).mono w.property.le).envelope
  obtain ⟨D, hD⟩ := (finite_range C).bddAbove
  refine ⟨max 1 D, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro f hf p A B hb w hw
  exact (hC ⟨w, hw⟩ hf hb).trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (hD (mem_range_self _))) (hb.nonneg.trans hb.push))

end

/-!
## Piecewise Sobolev gain through slab tops

Start with the spectral estimate (L² → H¹ on smooth periodic inputs).
Apply to a masked input, cutting it off in time as well and periodizing.
The derivatives in question converge pointwise off the wall, before the
top; as the cutoff retreats to the top we can therefore pass the estimate
to the limit. Higher estimates follow by applying this first-order estimate
to the differentiated terms.

-/

section

namespace Crop

open Real.smoothTransition

variable {a b t ε : ℝ}

def ψ (a b ε t : ℝ) :=
  Real.smoothTransition (4*(t-(a-1))) * Real.smoothTransition ((b-t) / |ε|)

theorem one (he : 0 < ε) (ht : t ∈ Icc (a-3/4) (b-ε)) : ψ a b ε t = 1 := by
  rw [ψ, one_of_one_le (by linarith [ht.1]), abs_of_pos he,
    one_of_one_le ((one_le_div he).mpr (by linarith [ht.2])), mul_one]

theorem range_ψ : ψ a b ε t ∈ Icc 0 1 :=
  ⟨mul_nonneg (nonneg _) (nonneg _),
    (mul_le_of_le_one_left (nonneg _) (le_one _)).trans (le_one _)⟩

theorem zero (ht : t ∉ Icc (a-1) b) : ψ a b ε t = 0 := by
  rcases not_and_or.mp ht with h|h
  · rw [ψ, zero_of_nonpos (by linarith), zero_mul]
  · rw [ψ, zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg ε)), mul_zero]

theorem smooth : ContDiff ℝ ∞ (ψ a b ε) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul
      (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _))

variable [Period] {f : ESU → E}
def g (a b : ℝ) (f : ESU → E) (ε : ℝ) :=
  wrap (a-2) fun p => ψ a b ε p.1 • masked ε f p

theorem per : Per (g a b f ε) := per_wrap _ _

variable (hb : b ≤ a + 1)
include hb

theorem room : b < a-2 + Period.len := by
  have : 2*Real.pi ≤ Period.len :=
    le_mul_of_one_le_right (by positivity) Period.valid
  linarith [Real.two_le_pi]

theorem cell_ge : slabVol (Icc a b) ≤ cellVol (a-2) := by
  refine Measure.restrict_mono ?_ le_rfl
  intro p hp
  exact ⟨⟨(sub_lt_self _ (by norm_num)).trans_le hp.1, hp.2.trans (room hb).le⟩, trivial⟩

variable [LocalPWAPI]

theorem cm (hf : PW univ f) : Cm ESU ∞ (g a b f ε) := by
  apply Wraps.cm _ ((ESU.cm_fst.postcomp smooth).smul ((clear hf).cm_masked ε))
  apply Wraps.of_supp (show a-2 < a-1 by linarith) (room hb)
  intro p hp
  by_contra ht
  exact hp (by simp [zero ht])

omit [LocalPWAPI] in
theorem eq (he : 0 < ε) {p : ESU} (hp : p.1 ∈ Icc (a-3/4) (b-ε)) :
    g a b f ε p = masked ε f p := by
  rw [g, wrap_eq _ ⟨by linarith [hp.1], by linarith [hp.2, room hb]⟩, one he hp, one_smul]

omit hb [Period] [LocalPWAPI] in
private theorem squeeze {c : ℝ} (hc : c ∈ Icc 0 1) (x : E) :
    ‖c • x‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg hc.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hc.2

omit hb in
theorem cost (hf : PW univ f) :
    lpNorm (g a b f ε) 2 (cellVol (a-2)) ≤ lpNorm f 2 (slabVol (Icc (a-1) b)) := by
  have hm : MemLp f 2 (slabVol (Icc (a-1) b)) :=
    (hf.mono (subset_univ _)).memLp_slab
  have hs := SlabLaw.ms_slab (measurableSet_Icc (a := a-1) (b := b))
  have hi := (memLp_indicator_iff_restrict hs).mpr hm
  have le : cellVol (a-2) ≤ volESU := Measure.restrict_le_self
  refine (ltwo_mono (hi.mono_measure le) ?_).trans ((ltwo_mono_measure hi le).trans ?_)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)]
      with p hp
    rw [g, wrap_eq _ hp.1]
    by_cases ht : p ∈ Slab (Icc (a-1) b)
    · rw [indicator_of_mem ht]
      exact (squeeze range_ψ _).trans (squeeze (hide.bound ..) _)
    · rw [zero ht, zero_smul, norm_zero]
      exact norm_nonneg _
  · apply (ENNReal.ofReal_le_ofReal_iff lpNorm_nonneg).mp
    rw [ofReal_lpNorm hi, ofReal_lpNorm hm, eLpNorm_indicator_eq_eLpNorm_restrict hs]
    exact le_rfl

theorem output_germ {L : Lag E F} (h : L.Valid) (hf : PW univ f) {p : ESU}
    (hp : p.1 ∈ Ico a b) :
    ∀ᶠ ε in 𝓝[>] 0, L.act (g a b f ε) =ᶠ[𝓝 p] L.act (masked ε f) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hp.2))] with ε he he'
  change ε < _ at he'
  rw [← h.physical_eq (Tame.of_continuous (cm hb hf).continuous),
    ← h.physical_eq ((clear hf).tame ε)]
  have hx : p.1 ∈ Ioo (a-1/4) (b-ε) := ⟨by linarith [hp.1], by linarith⟩
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds hx)]
    with x hx
  apply physical_memory
  intro y hy
  exact eq hb he ⟨(show a-3/4 ≤ x.1 - 1/2 by linarith [hx.1]).trans hy.1.1,
    hy.1.2.trans hx.2.le⟩

end Crop

private theorem ae_free : ∀ᵐ p ∂volESU, p ∈ free := by
  simpa [free, ae_iff] using SlabLaw.vol_wall

private theorem ae_ok {a b : ℝ} :
    ∀ᵐ p ∂slabVol (Icc a b), p ∈ free ∧ p.1 ∈ Ico a b := by
  have hn : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff]
  have ht : ∀ᵐ p ∂volESU, p.1 ≠ b :=
    Measure.quasiMeasurePreserving_fst.ae hn
  filter_upwards [ae_restrict_mem (SlabLaw.ms_slab measurableSet_Icc),
    ae_restrict_of_ae ae_free, ae_restrict_of_ae ht] with p hp hw ht
  exact ⟨hw, hp.1, hp.2.lt_of_ne ht⟩

variable [BaseAPI]

omit [NormedSpace ℝ E] in
private theorem cell [Period] {f : ESU → E} (hp : Per f) (hc : Continuous f) (s) :
    MemLp f 2 (cellVol s) ∧ lpNorm f 2 (cellVol s) = lpNorm f 2 cylVol := by
  have hm := memLp_cylVol (p := 2) hc
  refine ⟨hp.memLp_cell hm s, ?_⟩
  have he : f ∘ cylWrap = f := funext hp.wrap
  simpa only [he] using ltwo_comp hm (mp_cylWrap s)

variable [LagChartAPI] [Osc.API] [LocalGeoAPI] [BealsAPI]
  [SymbolAPI] [StationAPI] [LocalPWAPI]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {L : Lag E F}

theorem Valid.base_word (h : L.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b}, b ≤ a+1 → ∀ {f}, PW univ f →
      ∀ w : List (Fin 4), w.length ≤ 1 →
        MemLp (Ederivs w (L.physical f)) 2 (slabVol (Icc a b)) ∧
        lpNorm (Ederivs w (L.physical f)) 2 (slabVol (Icc a b)) ≤
          C * lpNorm f 2 (slabVol (Icc (a-1) b)) := by
  obtain ⟨C, hC, hgain⟩ := h.gain_cylinder
  refine ⟨C, hC, ?_⟩
  intro a b hb f hf w hw
  let : Period := ⟨1, le_rfl⟩
  let μ := slabVol (Icc a b)
  let B := C * lpNorm f 2 (slabVol (Icc (a-1) b))
  let v := Ederivs w (L.physical f)
  let u (ε) := Ederivs w (L.act (Crop.g a b f ε))
  have limit : ∀ᵐ p ∂μ, Tendsto (fun ε => u ε p) (𝓝[>] 0) (𝓝 (v p)) := by
    filter_upwards [ae_ok] with p hp
    have ht : Tendsto (fun ε => Ederivs w (L.act (masked ε f)) p)
        (𝓝[>] 0) (𝓝 (v p)) := by
      unfold v
      match w with
      | [] => exact h.tendsto_value hf p
      | [i] => exact h.tendsto_derivative hf hp.1 i
      | _::_::_ => simp at hw
    apply ht.congr'
    filter_upwards [Crop.output_germ hb h hf hp.2] with ε he
    exact frDs_congr _ _ he.symm
  have bound ε : MemLp (u ε) 2 μ ∧ eLpNorm (u ε) 2 μ ≤ ENNReal.ofReal B := by
    have hc := Crop.cm (ε := ε) hb hf
    have hd := h.cm_act hc
    have hu : Per (u ε) :=
      (h.per_act (Tame.of_continuous hc.continuous) Crop.per).ederivs w
        (hd.of_le (by exact_mod_cast le_top (α := ℕ∞) (a := w.length)))
    obtain ⟨hm, he⟩ := cell hu (hd.Ederivs w).continuous (a-2)
    have hk := hm.mono_measure (Crop.cell_ge hb)
    refine ⟨hk, ?_⟩
    rw [← ofReal_lpNorm hk]
    apply ENNReal.ofReal_le_ofReal
    apply (ltwo_mono_measure hm (Crop.cell_ge hb)).trans
    rw [he]
    apply (hgain w hw Crop.per hc).trans
    rw [← (cell Crop.per hc.continuous (a-2)).2]
    exact mul_le_mul_of_nonneg_left (Crop.cost hf) hC.le
  have meas ε := (bound ε).1.aestronglyMeasurable
  have mv := aestronglyMeasurable_of_tendsto_ae _ meas limit
  have hb := Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun ε => (bound ε).2) meas mv limit
  have hm : MemLp v 2 μ := (hb.trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_lpNorm hm] at hb
  exact ⟨hm, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le lpNorm_nonneg)).mp hb⟩

/-! ## Higher orders -/

theorem Form.gain {k} {G : (ESU → E) → ESU → F} (h : Form k G) :
    ∃ C : ℝ, ∀ {a b}, b ≤ a+1 → ∀ {f}, PW univ f →
      DGood 1 (slabVol (Icc a b)) (G f) ∧
      dNorm 1 (slabVol (Icc a b)) (G f) ≤
        C * dNorm k (slabVol (Icc (a-1) b)) f := by
  induction h with
  | @lag L h w hw =>
    obtain ⟨C, hC, hb⟩ := h.base_word
    refine ⟨∑ _ ∈ frameWords 1, C, ?_⟩
    intro a b hab f hf
    have hd := hf.eds isOpen_univ w
    refine ⟨⟨ae_ok.mono fun _ hp => ?_, fun v hv => (hb hab hd v hv).1⟩, ?_⟩
    · simpa using h.regular hd hp.1
    · rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v hv => (hb hab hd v (mem_frameWords.mp hv)).2.trans
        (mul_le_mul_of_nonneg_left (dNorm_bound hw) hC.le)
  | @point A h w hw =>
    obtain ⟨C, hC, he⟩ := exists_dNorm_stationary_clm 1 (h.of_le (by simp))
    refine ⟨C, ?_⟩
    intro a b _ f hf
    have hd : DGood 1 (slabVol (Icc (a-1) b)) (Ederivs w f) :=
      ⟨ae_ok.mono (fun _ hp => ((clear hf hp.1).Ederivs _).of_le (by simp)),
        ((hf.eds isOpen_univ w).mono (subset_univ _)).dFits_slab _⟩
    have sub : slabVol (Icc a b) ≤ slabVol (Icc (a-1) b) := by
      refine Measure.restrict_mono ?_ le_rfl
      exact fun _ hp => ⟨(sub_le_self _ zero_le_one).trans hp.1, hp.2⟩
    obtain ⟨hg, hb⟩ := he hd
    exact ⟨hg.mono_measure sub, (hg.dNorm_mono_measure sub).trans (hb.trans
      (mul_le_mul_of_nonneg_left (dNorm_eds (by omega)) hC.le))⟩
  | add _ _ ig ih =>
    obtain ⟨C, ig⟩ := ig
    obtain ⟨D, ih⟩ := ih
    refine ⟨C+D, ?_⟩
    intro a b hab f hf
    obtain ⟨hg, hg'⟩ := ig hab hf
    obtain ⟨hh, hh'⟩ := ih hab hf
    rw [add_mul]
    exact ⟨hg.add hh, (hg.dNorm_add hh).trans (add_le_add hg' hh')⟩
  | @congr G H _ he ig =>
    obtain ⟨C, ig⟩ := ig
    refine ⟨C, ?_⟩
    intro a b hab f hf
    obtain ⟨hg, hg'⟩ := ig hab hf
    have eq : ∀ᵐ p ∂slabVol (Icc a b), H f =ᶠ[𝓝 p] G f :=
      ae_ok.mono fun _ hp => mem_of_superset (open_free.mem_nhds hp.1) (he hf)
    rw [dNorm_congr eq]
    exact ⟨hg.congr eq, hg'⟩

theorem Valid.gain (h : L.Valid) (k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b}, b ≤ a+1 → ∀ {f}, PW univ f →
      dNorm (k+1) (slabVol (Icc a b)) (L.physical f) ≤
        C * dNorm k (slabVol (Icc (a-1) b)) f := by
  have hg (w : List (Fin 4)) (hw : w.length ≤ k+1) :=
    ((Form.derivatives h w.tail).mono (k' := k)
      (by rw [List.length_tail]; omega)).gain
  choose! C hC using hg
  refine ⟨max 1 (∑ w ∈ frameWords (k+1), C w), lt_max_of_lt_left zero_lt_one, ?_⟩
  intro a b hb f hf
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) dNorm_nonneg)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w hw
  refine le_trans ?_ (hC w (mem_frameWords.mp hw) hb hf).2
  cases w with
  | nil => exact dNorm_bound (w := []) (by simp)
  | cons i _ => exact dNorm_bound (w := [i]) (by simp)

end

/-!
## Short lags

Over short lags only the velocity integral contributes. It has finite
speed in the polar coordinate. Near the spatial center we also have the
line-integral representation in exponential coordinates.

-/

section

open scoped Real

section
open S3

theorem triangle (p q : S3) : chi (p*q) ≤ chi p + chi q := by
  rcases le_total π (chi p + chi q) with h|h
  · exact (chi_le_pi _).trans h
  apply (Real.strictAntiOn_cos.le_iff_ge
    ⟨add_nonneg (chi_nonneg _) (chi_nonneg _), h⟩
    ⟨chi_nonneg _, chi_le_pi _⟩).mp
  simp only [Real.cos_add, cos_chi, sin_chi]
  exact sub_le_sub_left (dotProduct_le _ _) _

theorem turn (p q : S3) : |chi (p*q) - chi q| ≤ chi p := by
  have h := triangle p⁻¹ (p*q)
  have he : chi p⁻¹ = chi p := by unfold chi; rw [z_inv]
  rw [inv_mul_cancel_left, he] at h
  exact abs_le.mpr ⟨by linarith, sub_le_iff_le_add.mpr (triangle p q)⟩

theorem bound (v : V 3) : chi (stereo v) ≤ π * ((1/2) * rad v) := by
  let w := (1/2 : ℝ) • v
  let x := chi (stereo v)
  have hz : z (stereo v) = 2 / (1 + rad w ^ 2) - 1 := by
    change (sph.param true w) (Fin.last 3) = _
    rw [sph.param, Fin.snoc_last, sph.factor, rad_sq]
    exact one_mul _
  have hs : Real.sin (x/2) ^ 2 = rad w ^ 2 / (1 + rad w ^ 2) := by
    rw [Real.sin_sq_eq_half_sub, show 2*(x/2) = x by ring, cos_chi, hz]
    field_simp
    ring
  have hu : Real.sin (x/2) ≤ rad w :=
    le_of_sq_le_sq (hs.trans_le (div_le_self (sq_nonneg _)
      (le_add_of_nonneg_right (sq_nonneg _)))) (rad_nonneg _)
  have hw : rad w = 1/2 * rad v := by
    dsimp only [w]
    rw [rad_smul, abs_of_pos (by norm_num)]
  rw [← hw]
  apply (div_le_iff₀' Real.pi_pos).mp
  rw [show x / π = 2 / π * (x / 2) by ring]
  exact (Real.mul_le_sin (div_nonneg (chi_nonneg _) zero_le_two)
    (div_le_div_of_nonneg_right (chi_le_pi _) zero_le_two)).trans hu

theorem sample_bound {v : V 3} (hv : slow v) (q : S3) {l : ℝ} (hl : 0 < l) :
    |chi (sample q l v) - chi q| ≤ π * l := by
  refine (turn (stereo (-l • v)) q).trans ((bound _).trans ?_)
  rw [rad_smul, abs_neg, abs_of_pos hl]
  have : l * rad v ≤ l * (1/16) := mul_le_mul_of_nonneg_left hv hl.le
  exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
end

namespace Valid

variable [LocalPWAPI] {L : Lag E F}

theorem recent (h : L.Valid) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {l}, l ≤ δ →
    ∀ {p f}, PW univ f →
    EqOn f 0 (splitSlab (Icc (p.1 - 1) (p.1 - l))) →
      L.physical f p = ∫ s in Ioc 0 l, ∫ v, L.nearFn (off f) p s v := by
  obtain ⟨d, hd, he⟩ := h.far_supp
  refine ⟨min (d/2) (1/2), by positivity, ?_⟩
  intro l hl p f hf hearly
  rw [h.physical_eq_off hf, h.act_layer (tame_off hf)]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc le_rfl (le_min_iff.mp hl).2) ?_).trans ?_
  · rintro s ⟨⟨hs, hs'⟩, hs''⟩
    have ht : p.1-s ∈ Icc (p.1 - 1) (p.1 - l) :=
      ⟨sub_le_sub_left (hs'.trans (by norm_num)) _,
       sub_le_sub_left (le_of_not_ge (fun h => hs'' ⟨hs, h⟩)) _⟩
    have ho v : off f (look p s v) = 0 := by
      by_cases hv : ESU.z (look p s v) = 0
      · exact off_wall hv
      · exact (off_eq hv).trans (hearly ⟨ht, hv⟩)
    simp [layer, integrand, ho]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hz r : L.far p.2 s r = 0 :=
      not_ne_iff.mp fun hn => by linarith [(he hn).1, hs.2, (le_min_iff.mp hl).1]
    rw [h.layer_eq (tame_off hf)]
    simp [farFn, hz]

theorem speed (h : L.Valid) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {l}, 0 < l → l ≤ δ →
    ∀ {p : ESU} {f}, PW univ f →
    EqOn f 0 (splitSlab (Icc (p.1 - 1) (p.1 - l))) →
    (∀ x ∈ splitSlab (Icc (p.1 - l) p.1), |ESU.chi x - ESU.chi p| ≤ C * l → f x = 0) →
    L.physical f p = 0 := by
  obtain ⟨δ, hδ, he⟩ := h.recent
  refine ⟨δ, π, hδ, Real.pi_pos, ?_⟩
  intro l _ hl p f hf hearly hzero
  rw [he hl hf hearly]
  have ha s (hs : s ∈ Ioc 0 l) v : L.nearFn (off f) p s v = 0 := by
    unfold nearFn
    by_cases hn : L.near p.2 s v = 0
    · rw [hn]
      rfl
    let x : ESU := (p.1 - s, sample p.2 s v)
    have hx : off f x = 0 := by
      by_cases hz : ESU.z x = 0
      · exact off_wall hz
      · rw [off_eq hz]
        exact hzero x ⟨⟨sub_le_sub_left hs.2 _, sub_le_self _ hs.1.le⟩, hz⟩
          ((sample_bound (h.near_supp hn).2 _ hs.1).trans
            (mul_le_mul_of_nonneg_left hs.2 Real.pi_pos.le))
    rw [hx, map_zero]
  refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0)
    (fun s hs => by simp [ha s hs])).trans (integral_zero ..)

variable [LagChartAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem kernel (h : L.Valid) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : V 4 × V 3 × ℝ → E →L[ℝ] F,
    ContDiff ℝ ∞ K ∧ (∀ x v s, 1/2 < rad v → K (x, v, s) = 0) ∧
    ∀ {l}, 0 < l → l ≤ δ →
    ∀ {x : V 4}, rad (space x) ≤ δ → ∀ {f}, PW univ f →
    EqOn f 0 (splitSlab (Icc (x 0 - 1) (x 0 - l))) →
    L.physical f (ESU.exp x) =
      ∫ v, ∫ s in Ioc 0 l, K (x, v, s) (f (ESU.exp (x - s • vecT 1 v))) := by
  obtain ⟨d₁, h₁, he⟩ := h.recent
  obtain ⟨d₂, h₂, A, hA, hzero⟩ := h.geometry.center
  have hd : ContDiff ℝ ∞ (space : V 4 → V 3) :=
    contDiff_pi.mpr fun i => contDiff_apply _ _ i.succ
  refine ⟨min (1/2) (min d₁ d₂), by positivity,
    fun w => A (space w.1, w.2.2, w.2.1),
    hA.smooth.comp ((hd.comp contDiff_fst).prodMk
      (contDiff_snd.snd.prodMk contDiff_snd.fst)),
    fun _ _ _ => hzero _ _ _, ?_⟩
  intro l _ hl x hx f hf hearly
  simp only [le_min_iff] at hl hx
  rw [he hl.2.1 hf hearly]
  let Y (s : ℝ) (v : V 3) : ESU := (x 0 - s, S3.exp (space x - s • v))
  let F s v := A (space x, s, v) (off f (Y s v))
  have ht : Tame (Function.uncurry F) :=
    (Tame.of_continuous (hA.smooth.continuous.comp
      (continuous_const.prodMk continuous_id))).clm_apply
        ((tame_off hf).comp ((continuous_const.sub continuous_fst).prodMk
          ((S3.cd_exp (k := ∞)).continuous.comp
            (continuous_const.sub (continuous_fst.smul continuous_snd)))))
  calc
    _ = ∫ s in Ioc 0 l, ∫ v, F s v :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs =>
        hA.formula hx.2.2 hs.1 (hs.2.trans hl.2.2) (fun q => off f (x 0 - s, q))
    _ = ∫ v, ∫ s in Ioc 0 l, F s v := by
      apply integral_integral_swap
      have hc : IsCompact (tsupport A) := hA.compact
      apply ht.integrable_supp (hc.image continuous_snd)
      rintro ⟨s, v⟩ hn
      refine ⟨(space x, s, v), subset_closure ?_, rfl⟩
      exact fun hz => hn (by simp [Function.uncurry, F, hz])
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall fun v => setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      dsimp only [F]
      by_cases hv : 1/2 < rad v
      · simp [hzero _ _ _ hv]
      have hz : 0 < ESU.z (Y s v) := by
        change 0 < S3.z (S3.exp _)
        rw [S3.z_exp]
        have ha := rad_sub_le (space x) (s • v)
        rw [rad_smul, abs_of_pos hs.1] at ha
        have hm := mul_le_mul (hs.2.trans hl.1) (le_of_not_gt hv)
          (rad_nonneg _) (by norm_num)
        apply Real.cos_pos_of_mem_Ioo
        exact ⟨(neg_lt_zero.mpr (by positivity)).trans_le (rad_nonneg _),
          by linarith [hx.1, Real.two_le_pi]⟩
      have hy : ESU.exp (x - s • vecT 1 v) = Y s v := by
        have hs : space (x - s • vecT 1 v) = space x - s • v := by
          change space x - s • space (vecT 1 v) = _
          rw [space_vecT]
        rw [ESU.exp, hs]
        simp [Y]
      rw [off_eq hz.ne', hy]

end Valid
end

/-!
## Retarded operators for lag kernels

The finite expansion bounds derivatives on each side; extend up to
the wall using bounded higher derivatives. Assemble the analytic
lag-kernel contract.

-/

section

open SlabLaw Action

theorem pw_halves [HalfTheory] {g : ESU → F}
    (h : CmOn ESU ∞ g ESU.half) (hm : CmOn ESU ∞ g {p | ESU.z p ≤ 0}) :
    PW univ g := by
  let m := ESU.mirror
  have hm' : CmOn ESU ∞ (g ∘ m) ESU.half :=
    hm.comp ESU.cd_mirror.cdOn (fun p hp => by
      change ESU.z (ESU.mirror p) ≤ 0
      rw [ESU.z_mirror, neg_nonpos]; exact hp)
  refine ⟨halfExt g, halfExt (g ∘ m) ∘ m, ?_, ?_,
    fun _ _ => .of_forall (cm_halfExt le_rfl h),
    fun _ _ => .of_forall ((cm_halfExt le_rfl hm').comp ESU.cd_mirror)⟩
  · exact fun p hp => (halfExt_half (show 0 ≤ ESU.z p from le_of_lt hp.2)).symm
  · intro p hp
    have hz : 0 ≤ ESU.z (m p) := by
      rw [show m = ESU.mirror from rfl, ESU.z_mirror]
      exact neg_nonneg.mpr (le_of_lt hp.2)
    rw [Function.comp_apply, halfExt_half hz, Function.comp_apply,
      show m = ESU.mirror from rfl, ESU.mirror_mirror]

variable [HalfTheory] [LagChartAPI] [LocalPWAPI]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {L : Lag E F}

theorem Valid.pw (h : L.Valid) {f} (hf : PW univ f) :
    PW univ (L.physical f) := by
  have hc := h.continuous hf
  have hs : Clear (L.physical f) := (Form.derivatives h []).clear_result hf
  have hb {s : Set ESU} (hfree : s ⊆ free) k p :
      ∃ C, ∀ᶠ y in 𝓝[s] p, eNorm k (L.physical f) y ≤ C := by
    obtain ⟨K, hK, hp⟩ := exists_compact_mem_nhds p
    apply bdd_of_words
    intro w
    obtain ⟨C, hC⟩ := (Form.derivatives h w).bounded hf hK
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hp] with y hy hy'
    exact hC y hy' (hfree hy)
  apply pw_halves
  · rw [← iSlab_univ, ← closure_univ]
    exact criterion_bdd isOpen_univ convex_univ hc.continuousOn
      (fun _ hp => hs (ne_of_gt hp.2))
      (fun k p _ => hb (fun _ hp => ne_of_gt hp.2) k p)
  · rw [← iSlabD_univ, ← closure_univ]
    exact criterion_bddD isOpen_univ convex_univ hc.continuousOn
      (fun _ hp => hs (ne_of_lt hp.2))
      (fun k p _ => hb (fun _ hp => ne_of_lt hp.2) k p)

variable [BaseAPI] [Osc.API] [LocalGeoAPI] [BealsAPI] [SymbolAPI] [StationAPI]

theorem Valid.retarded (h : L.Valid) : Retarded L.physical where
  memory_half := physical_memory
  pw := h.pw
  continuous := h.continuous
  smooth hf := by
    rw [h.physical_eq (.of_continuous hf.continuous)]
    exact h.cm_act hf
  shift := h.physical_shift
  deriv := h.derivative_time
  gain k := by
    obtain ⟨C, hC, H⟩ := h.gain k
    exact ⟨C, hC, fun _ => H⟩
  sup k := by
    obtain ⟨C, hC, H⟩ := h.envelope k
    refine ⟨C, hC, ?_⟩
    intro p hp f hf A B hA hB lo hi
    exact H hf ⟨hp, hA, hB, lo, hi⟩
  speed := h.speed
  kernel := h.kernel

variable {I J : Type} [Fintype I] [Fintype J]

theorem Valid.pair (h : L.Valid) (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ)) :
    L.Pair d e L.physical (L.spectral d e) where
  retarded := h.retarded
  on_smooth hf := h.physical_eq (.of_continuous hf.continuous)
  cf {inst} {f} hp hf := by
    have hp' : Per (off f) := by
      intro p
      by_cases hz : ESU.z p = 0
      · rw [off_wall (show ESU.z (ESU.shift _ p) = 0 from hz), off_wall hz]
      · rw [off_eq (show ESU.z (ESU.shift _ p) ≠ 0 from hz), off_eq hz, hp p]
    have ha : f =ᵐ[cylVol] off f := by
      have hv : ∀ᵐ q ∂area3, S3.z q ≠ 0 := by
        rw [ae_iff]
        simpa using area_wall
      exact ((Measure.quasiMeasurePreserving_snd (μ := timeVol)).ae hv).mono
        (fun _ hz => (off_eq hz).symm)
    rw [Pack.cf_congr d ha, h.spectral_cf d e (tame_off hf) hp', h.physical_eq_off hf]
  station := h.station d e
  principal := h.principal d e
  far_only m ho := h.far_station d e ho m

theorem analysisProvider : LagAnalysis where
  analyze h d e := by
    have := d.symm.finiteDimensional
    have := e.symm.finiteDimensional
    exact ⟨_, _, h.pair d e⟩

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Lag.analysisProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag
