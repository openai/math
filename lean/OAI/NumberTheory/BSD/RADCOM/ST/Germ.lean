module
public import OAI.NumberTheory.BSD.RADCOM.ST.RotationFacts
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
import OAI.NumberTheory.BSD.RADCOM.ST.Vague

noncomputable section
set_option autoImplicit false
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM


namespace EvalBase

/-- Full-measure filter, for an ultrafilter `U` on the window center index. -/
def full (B : EvalBase) (U : Ultrafilter ℝ) : Filter (ℝ × B.Site) where
  sets := {s | Tendsto (fun n ↦ B.β {x | (n,x) ∉ s}) U (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ ↦ zero_le) (fun _ ↦ measure_mono fun _ ↦ mt (@hst _))
  inter_sets := by
    rintro s t (hs : Tendsto _ _ _) (ht : Tendsto _ _ _)
    have h := hs.add ht
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ zero_le) fun n ↦ le_trans (measure_mono ?_) (measure_union_le ..)
    exact fun _ hx ↦ not_and_or.mp hx

lemma full_time (B : EvalBase) (U : Ultrafilter ℝ) :
    Tendsto Prod.fst (B.full U) U := by
  intro s hs
  change Tendsto (fun n ↦ B.β {x : B.Site | n ∉ s}) U (𝓝 0)
  exact tendsto_const_nhds.congr' (mem_of_superset hs fun n hn ↦ by simp [hn])

end EvalBase

namespace Rotation
variable {B : EvalBase} {G : QGroup} {R : Rotation B G}
variable {U : Ultrafilter ℝ}

lemma realize (hU : U.toFilter ≤ atTop)
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    {F : ℝ → B.Site → X}
    (hm : ∀ᶠ n in U.toFilter, AEMeasurable (F n) B.β)
    {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    (hv : VagueTendsto (fun n ↦ Measure.map (F n) B.β) U ν)
    {x} (hx : x ∈ ν.support)
    {proj : X → Z G} (hc : Continuous proj) (hp : ∀ n i, proj (F n i) = R.θ n i) :
    ∃ g : R.Germ, g.U = U ∧ g.z = proj x ∧ Tendsto (uncurry F) g.u.toFilter (𝓝 x) := by
  let l := B.full U ⊓ comap (uncurry F) (𝓝 x)
  have : l.NeBot := by
    refine inf_neBot_iff.mpr ?_
    rintro s (hs : Tendsto _ _ _) t ⟨w,hw,ht⟩
    obtain ⟨c,hc',hc⟩ := hv.near_support hx (interior_mem_nhds.mpr hw)
    obtain ⟨n,⟨hnm,hnc⟩,hns⟩ := ((hm.and hc).and (hs.eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hc')))).exists
    rw [Measure.map_apply_of_aemeasurable hnm isOpen_interior.measurableSet] at hnc
    by_contra hf
    apply hns.not_ge (hnc.trans (measure_mono ?_))
    exact fun i hi his ↦ hf ⟨(n,i), his, ht (show F n i ∈ w from interior_subset hi)⟩
  let u := Ultrafilter.of l
  have hf : u.toFilter ≤ B.full U := (Ultrafilter.of_le l).trans inf_le_left
  have ht := (B.full_time U).mono_left hf
  have he : u.map Prod.fst = U := Ultrafilter.eq_of_le ht
  have hF : Tendsto (uncurry F) u.toFilter (𝓝 x) :=
    tendsto_iff_comap.mpr ((Ultrafilter.of_le l).trans inf_le_right)
  refine ⟨⟨u, proj x, ht.mono_right hU, ?_, ?_⟩, he, rfl, hF⟩
  · exact ((hc.tendsto x).comp hF).congr fun i ↦ hp i.1 i.2
  · intro A hA
    rw [he] at hA
    apply hf
    change Tendsto (fun n ↦ B.β {i | ¬ i ∉ A n}) _ _
    simpa using hA

public theorem Germ.tendsto_limUnder (g : R.Germ) {a b : ℝ}
    (hz : g.z.t ∈ Ioo a b) {obs : ℝ → B.Site → ℝ} {C : ℝ}
    (hb : ∀ᶠ n in g.U.toFilter, ∀ x ∈ B.band n a b, |obs n x| ≤ C) :
    Tendsto (uncurry obs) g.u.toFilter (𝓝 (limUnder g.u.toFilter (uncurry obs))) := by
  have bd : ∀ᶠ i in g.u.toFilter, uncurry obs i ∈ Icc (-C) C := by
    filter_upwards [g.eventually_band hz, g.tendsto_U.eventually hb]
      with i hi hn using abs_le.mp (hn _ hi)
  obtain ⟨_,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds (g.u.map (uncurry obs))
    (le_principal_iff.mpr bd)
  rw [Tendsto.limUnder_eq (show Tendsto (uncurry obs) g.u.toFilter _ from ht)]
  exact ht

namespace Haar
variable (H : R.Haar)
include H

/-- Every point in phase space is attained by a germ, even over a specified ultrafilter. -/
public theorem exists_germ (hU : U.toFilter ≤ atTop) (z : Z G) :
    ∃ g : R.Germ, g.U = U ∧ g.z = z := by
  obtain ⟨g,he,hz,-⟩ := realize hU (.of_forall fun n ↦ (R.measurable_θ n).aemeasurable)
    (VagueTendsto.mono H hU)
    (show z ∈ (kappa G).support by rw [Measure.support_eq_univ]; trivial)
    continuous_id (R := R) (fun _ _ ↦ rfl)
  exact ⟨g, he, hz⟩

section Joint
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    {F : ℝ → B.Site → X}

lemma joint_limit (hU : U.toFilter ≤ atTop)
    (hm : ∀ n, AEMeasurable (F n) B.β)
    {proj : X → Z G} (hp : IsProperMap proj) (eq : ∀ n i, proj (F n i) = R.θ n i) :
    (∀ n, IsFiniteMeasureOnCompacts (Measure.map (F n) B.β)) ∧
    ∃ ν : Measure X, IsFiniteMeasureOnCompacts ν ∧
      VagueTendsto (fun n ↦ Measure.map (F n) B.β) U ν ∧
      MeasurePreserving proj ν (kappa G) := by
  let μ (n) := Measure.map (F n) B.β
  have push (n) (meas : AEMeasurable (F n) B.β) : Measure.map proj (μ n) = R.window n := by
    dsimp only [μ]
    rw [AEMeasurable.map_map_of_aemeasurable hp.continuous.measurable.aemeasurable meas,
      show proj ∘ F n = R.θ n from funext (eq n)]
    rfl
  have bd (n K) (hK : IsCompact K) : μ n K ≤ R.window n (proj '' K) := by
    rw [← push n (hm n), Measure.map_apply hp.continuous.measurable
        (hK.image hp.continuous).measurableSet]
    exact measure_mono (subset_preimage_image ..)
  have fin (n) : IsFiniteMeasureOnCompacts (μ n) :=
    ⟨fun K hK ↦ lt_of_le_of_lt (bd n K hK) (hK.image hp.continuous).measure_lt_top⟩
  have hv := VagueTendsto.mono H hU
  have bdd (K) (hK : IsCompact K) : ∃ C, ∀ᶠ n in U.toFilter, (μ n).real K ≤ C := by
    have hc := hK.image hp.continuous
    obtain ⟨c,hc',hc''⟩ := exists_between (hc.measure_lt_top (μ := kappa G))
    exact ⟨_, (hv.compact_upper hc hc').mono fun n hn ↦
      ENNReal.toReal_mono hc''.ne ((bd n K hK).trans hn.le)⟩
  obtain ⟨ν,hν,hv'⟩ := VagueTendsto.exists_limit U bdd
  have := VagueTendsto.finite_map (ν := ν) hp
  refine ⟨fin, ν, hν, hv', hp.continuous.measurable, (hv'.map hp).unique ?_⟩
  exact fun f hc hk ↦ (hv f hc hk).congr' (Eventually.of_forall fun n ↦
    congrArg (fun m ↦ ∫ z, f z ∂m) (push n (hm n)).symm)

lemma joint_lower (hU : U.toFilter ≤ atTop)
    (hm : ∀ n, AEMeasurable (F n) B.β)
    {proj : X → Z G} (hp : IsProperMap proj) (eq : ∀ n i, proj (F n i) = R.θ n i)
    {c : X → ℝ} (hc : Continuous c) {a b : ℝ} {obs : ℝ → B.Site → ℝ}
    (agree : ∀ᶠ n in U.toFilter, ∀ i ∈ B.band n a b, c (F n i) = obs n i)
    {f : Z G → ℝ} (hf : IntegrableOn f (Z.t ⁻¹' Icc a b) (kappa G))
    (hle : ∀ g : R.Germ, g.U = U → g.z.t ∈ Ioo a b →
      f g.z ≤ limUnder g.u.toFilter (uncurry obs)) :
    ∀ r < ∫ z in Z.t ⁻¹' Icc a b, f z ∂kappa G,
      ∀ᶠ n in U.toFilter, r < ∫ x in B.band n a b, obs n x ∂B.β := by
  obtain ⟨fin,ν,finν,hv,projν⟩ := H.joint_limit hU hm hp eq
  have marg := kappa_time.comp projν
  let K := (Z.t ∘ proj) ⁻¹' Icc a b
  have hK : IsCompact K := hp.isCompact_preimage (Z.isCompact_t isCompact_Icc)
  have hproj := projν.restrict_preimage (Z.measurable_t (measurableSet_Icc (a := a) (b := b)))
  intro r hr
  have inner : ∀ᵐ x ∂ν, x ∈ K → (proj x).t ∈ Ioo a b :=
    marg.quasiMeasurePreserving.ae (p := fun t ↦ t ∈ Icc a b → t ∈ Ioo a b)
      (Ioo_ae_eq_Icc.symm.mono fun _ h ↦ h.mp)
  have lower : r < ∫ x in K, c x ∂ν := by
    have fi := hproj.integrable_comp_of_integrable hf
    have fi' := hproj.map_eq.symm ▸ (show Integrable f _ from hf)
    rw [← hproj.map_eq, integral_map hp.continuous.measurable.aemeasurable
      fi'.aestronglyMeasurable] at hr
    refine hr.trans_le (integral_mono_ae fi (hc.continuousOn.integrableOn_compact hK)
      ((ae_restrict_iff' hK.measurableSet).mpr ?_))
    filter_upwards [Measure.support_mem_ae, inner] with x hx hx' hxK
    obtain ⟨g,hg,hz,ht⟩ := realize hU (Eventually.of_forall hm) hv hx hp.continuous eq
    have hz' : g.z.t ∈ Ioo a b := hz.symm ▸ hx' hxK
    have ht' : Tendsto (uncurry obs) g.u.toFilter (𝓝 (c x)) := by
      refine ((hc.tendsto x).comp ht).congr' ?_
      filter_upwards [g.eventually_band hz', g.tendsto_U.eventually
        (show ∀ᶠ _ in g.U.toFilter, _ from hg.symm ▸ agree)] with i hi h
      exact h _ hi
    simpa only [hz, ht'.limUnder_eq] using hle g hg hz'
  have null : ν (frontier K) = 0 := by
    rw [← compl_mem_ae_iff]
    refine inner.mono fun x hx hf ↦ hf.2 ?_
    have hxK := hK.isClosed.closure_subset hf.1
    exact mem_interior_iff_mem_nhds.mpr
      ((Z.continuous_t.comp hp.continuous).tendsto x (Icc_mem_nhds (hx hxK).1 (hx hxK).2))
  have ht := hv.setIntegral hK.measurableSet hK.isBounded null hc
  filter_upwards [ht.eventually (lt_mem_nhds lower), Eventually.of_forall hm, agree] with n hn hmn ha
  refine hn.trans_eq ?_
  have pre : F n ⁻¹' K = B.band n a b := by
    ext
    simp [K, eq, EvalBase.mem_band]
  rw [setIntegral_map hK.measurableSet hc.aestronglyMeasurable hmn, pre]
  exact setIntegral_congr_fun (B.measurableSet_band n a b) (fun i ↦ ha i)

end Joint

variable {l : Filter ℝ} (hl : l ≤ atTop) {a b : ℝ} {obs : ℝ → B.Site → ℝ}
    (hi : ∀ᶠ n in l, IntegrableOn (obs n) (B.band n a b) B.β)
    {C : ℝ} (hb : ∀ᶠ n in l, ∀ x ∈ B.band n a b, |obs n x| ≤ C)
    {f : Z G → ℝ} (hf : IntegrableOn f (Z.t ⁻¹' Icc a b) (kappa G))

include hl hi hb hf

/-- Integral lower bound from all germs strictly inside the band. -/
public theorem integral_lower
    (hle : ∀ g : R.Germ, g.U.toFilter ≤ l → g.z.t ∈ Ioo a b →
      f g.z ≤ limUnder g.u.toFilter (uncurry obs)) :
    ∀ r < ∫ z in Z.t ⁻¹' Icc a b, f z ∂kappa G,
      ∀ᶠ n in l, r < ∫ x in B.band n a b, obs n x ∂B.β := by
  intro r hr
  refine mem_iff_ultrafilter.mpr fun U hU ↦ ?_
  have hC : -|C| ≤ |C| := neg_le_self (abs_nonneg _)
  classical
  -- Keep the joint map measurable also at the exceptional indices outside the filter.
  let obs' n := if IntegrableOn (obs n) (B.band n a b) B.β then
    (B.band n a b).indicator (obs n) else fun _ => 0
  let F (n) (x) := (R.θ n x, projIcc _ _ hC (obs' n x))
  have hm (n) : AEMeasurable (F n) B.β := by
    refine (R.measurable_θ n).aemeasurable.prodMk
      (continuous_projIcc.measurable.comp_aemeasurable ?_)
    dsimp only [obs']
    split
    · rename_i hn
      exact ((integrable_indicator_iff (B.measurableSet_band n a b)).mpr hn).aemeasurable
    · exact aemeasurable_const
  refine H.joint_lower (hU.trans hl) hm isProperMap_fst_of_compactSpace (fun _ _ ↦ rfl)
    (continuous_subtype_val.comp continuous_snd) ?_ hf (fun g hg ↦ hle g (hg.symm ▸ hU)) r hr
  filter_upwards [hb.filter_mono hU, hi.filter_mono hU] with n hn hi x hx
  have hx' := abs_le.mp ((hn x hx).trans (le_abs_self _))
  simp only [F, obs', ite_eq_left hi, Function.comp_apply, indicator_of_mem hx, projIcc_of_mem hC hx']

/-- Upper-bound version. -/
public theorem integral_upper
    (hle : ∀ g : R.Germ, g.U.toFilter ≤ l → g.z.t ∈ Ioo a b →
      limUnder g.u.toFilter (uncurry obs) ≤ f g.z) :
    ∀ r > ∫ z in Z.t ⁻¹' Icc a b, f z ∂kappa G,
      ∀ᶠ n in l, (∫ x in B.band n a b, obs n x ∂B.β) < r := by
  intro r hr
  have hle' (g : R.Germ) (hU : g.U.toFilter ≤ l) (hz : g.z.t ∈ Ioo a b) :
      -f g.z ≤ limUnder g.u.toFilter (uncurry (fun n x ↦ -obs n x)) :=
    (neg_le_neg (hle g hU hz)).trans_eq
      (g.tendsto_limUnder hz (hb.filter_mono hU)).neg.limUnder_eq.symm
  simpa only [integral_neg, neg_lt_neg_iff] using
    H.integral_lower hl (obs := fun n x ↦ -obs n x) (f := fun z ↦ -f z)
      (hi.mono fun _ hn ↦ hn.neg) (C := C) (by simpa) hf.neg hle' (-r)
      (by rwa [integral_neg, neg_lt_neg_iff])

public theorem integral_limit
    (heq : ∀ g : R.Germ, g.U.toFilter ≤ l → g.z.t ∈ Ioo a b →
      limUnder g.u.toFilter (uncurry obs) = f g.z) :
    Tendsto (fun n ↦ ∫ x in B.band n a b, obs n x ∂B.β) l
      (𝓝 (∫ z in Z.t ⁻¹' Icc a b, f z ∂kappa G)) :=
  tendsto_order.mpr
    ⟨H.integral_lower hl hi hb hf (fun g hg hz ↦ (heq g hg hz).ge),
     H.integral_upper hl hi hb hf (fun g hg hz ↦ (heq g hg hz).le)⟩

end Haar

namespace Germ
variable (g : R.Germ)

/-- Vanishing in `L¹` on a band gives vanishing at the germ. -/
public theorem tendsto_zero {a b : ℝ} (hz : g.z.t ∈ Ioo a b)
    {obs : ℝ → B.Site → ℝ}
    (hi : ∀ᶠ n in g.U.toFilter, IntegrableOn (obs n) (B.band n a b) B.β)
    (ht : Tendsto (fun n ↦ ∫ x in B.band n a b, |obs n x| ∂B.β) g.U.toFilter (𝓝 0)) :
    Tendsto (fun i ↦ obs i.1 i.2) g.u.toFilter (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let A (n) := {x | ε ≤ |obs n x|} ∩ B.band n a b
  have ht' := ENNReal.tendsto_ofReal (ht.div_const ε)
  rw [zero_div, ENNReal.ofReal_zero] at ht'
  have hA : Tendsto (fun n ↦ B.β (A n)) g.U.toFilter (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (.of_forall fun _ ↦ zero_le) (hi.mono fun n hn ↦ ?_)
    dsimp only [A]
    rw [← Measure.restrict_apply' (B.measurableSet_band n a b),
      ← ENNReal.ofReal_toReal (hn.abs.measure_ge_lt_top hε).ne]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hε).mpr
      (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hn.abs ε))
  filter_upwards [g.eventually_band hz, g.avoid A hA] with i hi h
  rw [Real.dist_0_eq_abs]
  exact not_le.mp fun h' ↦ h ⟨h', hi⟩

end Germ
end Rotation

public theorem EvalBase.tendsto_integral_band (B : EvalBase) (a b : ℝ)
    {f : B.Site → ℝ} (hf : Integrable f B.β) :
    Tendsto (fun n ↦ ∫ x in B.band n a b, f x ∂B.β) atTop (𝓝 0) := by
  rw [← integral_zero B.Site ℝ (μ := B.β)]
  simp only [← integral_indicator (B.measurableSet_band _ a b)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun n ↦ (hf.indicator (B.measurableSet_band n a b)).aestronglyMeasurable)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self ..)
    hf.norm (.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (logPrime x.1 - a)] with n hn
  exact (indicator_of_notMem (fun hx ↦ not_le_of_gt (sub_lt_comm.mp hn) hx.1) _).symm

public theorem Rotation.Germ.tendsto_zero_fixed {B : EvalBase} {G : QGroup} {R : Rotation B G}
    (g : R.Germ) {obs : B.Site → ℝ} (hi : Integrable obs B.β) :
    Tendsto (fun i ↦ obs i.2) g.u.toFilter (𝓝 0) := by
  obtain ⟨a,ha⟩ := exists_lt g.z.t
  obtain ⟨b,hb⟩ := exists_gt g.z.t
  exact g.tendsto_zero (obs := fun _ ↦ obs) (show g.z.t ∈ Ioo a b from ⟨ha,hb⟩)
    (.of_forall fun _ ↦ hi.integrableOn) ((B.tendsto_integral_band a b hi.abs).mono_left g.U_le)

end OAI.NumberTheory.BSD.RADCOM
