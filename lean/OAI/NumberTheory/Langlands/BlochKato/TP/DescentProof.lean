module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Descent
import OAI.NumberTheory.Langlands.BlochKato.TP.Envelope
import OAI.NumberTheory.Langlands.Profile.Zoom
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Pull
import OAI.NumberTheory.Langlands.FiberBand
import OAI.NumberTheory.Langlands.CylExtend

/-!
# Guard descent

* Spray: erode at q by taking the closed graph envelope of U;
  this respects the full output ceiling (see Envelope).
  Transport stabilizer integrates cylinders exactly.
* Seal: minimal cap from a dual erosion at q.
* Plateau: fill E constantly on the band and U at time zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open MeasureTheory.Langlands

open scoped NNReal

open Set TimeGroup FundamentalCurve.Contact _root_.MeasureTheory

section plateau

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private theorem time_strip {s : Set ℝ} (hs : MeasurableSet s) (hc : IsCompact (closure s))
    {h : ℝ} (hh : 0 ≤ h) :
    ∃ F : Profile K, F.mass = volume.real s * h ∧
      ∀ z, F z = s.indicator (fun _ ↦ h) z.1.toAdd := by
  let t (z : TimeGroup K) := z.1.toAdd
  have map : MeasurePreserving t (kappa K) volume :=
    preserving_toAdd.comp measurePreserving_fst
  have ms := hs.preimage map.measurable
  have pr : IsProperMap t := isProperMap_fst_of_compactSpace
  have cs := (pr.isCompact_preimage hc).of_isClosed_subset isClosed_closure
    (pr.continuous.closure_preimage_subset s)
  refine ⟨Profile.strip ms cs (NNReal.mk h hh), ?_, fun _ ↦ rfl⟩
  rw [Profile.mass_strip, measureReal_def, map.measure_preimage hs.nullMeasurableSet]; rfl

variable [SecondCountableTopology K] {Z : Type} [TopologicalSpace Z] [T2Space Z]
  [MulAction (TimeGroup K) Z] [ContinuousSMul (TimeGroup K) Z]

private theorem fill {x : Z} {p d e b : ℝ} (hp : 0 < p) (hd : 0 ≤ d) (he : 0 ≤ e)
    (f : Profile K)
    (h : ∀ a, a.1.toAdd ∈ Ico b (b+p) → d + e / scale a ≤ p * f a)
    (hper : HasPeriod (stab K x) p) :
    ∃ U E : Profile K,
      (∀ a z, 0 < E a → 0 < U z →
        E a + U z / scale (a * z⁻¹) ≤ f (a * z⁻¹)) ∧
      E.mass = d ∧ e ≤ U.fiber x x ∧
      ∀ a : TimeGroup K, d ≤ E.fiber x (a • x) := by
  obtain ⟨E, mass, hE⟩ := time_strip (K := K) (s := Ico b (b+p)) measurableSet_Ico
    (isCompact_Icc.closure_of_subset Ico_subset_Icc_self) (div_nonneg hd hp.le)
  obtain ⟨U, _, hU⟩ := time_strip (K := K) (measurableSet_singleton 0)
    isCompact_singleton.closure (div_nonneg he hp.le)
  refine ⟨U,E,fun a z ha hz ↦ ?_,?_,?_,fun a ↦ ?_⟩
  · have ha : a.1.toAdd ∈ Ico b (b+p) := by by_contra hn; simp [hE, hn] at ha
    have hz : z.1.toAdd = 0 := by by_contra hn; simp [hU, hn] at hz
    rw [hE, indicator_of_mem ha, hU, indicator_of_mem (mem_singleton_iff.mpr hz),
      div_right_comm e, ← add_div, div_le_iff₀' hp]
    exact h _ (by simpa [hz])
  · rw [mass, measureReal_def, Real.volume_Ico, add_sub_cancel_left,
      ENNReal.toReal_ofReal hp.le, mul_div_cancel₀ _ hp.ne']
  · rw [Profile.fiber_self]; simp_rw [hU]
    let D := stab K x
    change e ≤ ∫ z, (tau D ⁻¹' {0}).indicator (fun _ ↦ e/p) z ∂beta D
    have h0 : 0 ∈ grid p := hper.range_tau ▸ ⟨1,by simp⟩
    rw [integral_indicator ((measurableSet_singleton _).preimage (continuous_tau _).measurable),
      setIntegral_const, measureReal_def, hper.beta_time_singleton hp h0,
      ENNReal.toReal_ofReal hp.le, smul_eq_mul, mul_div_cancel₀ _ hp.ne']
  · have hb : UnitBand (stab K x) p := ⟨1, by rw [hper.span_pos hp]; simp⟩
    rw [Profile.fiber_onBand hper b hb (fun _ ↦ d/p) hE,
      indicator_of_mem (show a • x ∈ MulAction.orbit (TimeGroup K) x from ⟨a,rfl⟩), mul_div_cancel₀ _ hp.ne']

end plateau

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

omit [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem desc_cont {q : LieQuotient K} {F : Profile K} {f : Profile q.G}
    (hf : Continuous F) (he : ∀ z, f (TimeGroup.map q.proj z) = F z) : Continuous f := by
  have hm := ((isOpenMap_proj q).isQuotientMap (map_continuous _) (map_surjective q.proj_surjective))
  exact hm.continuous_iff.mpr (by simpa only [Function.comp_def, he] using hf)

private theorem desc_cap {q : LieQuotient K} {F G : Profile K} {x d} (f g : Profile q.G)
    (hs : SealAt F G x d) (hf : Continuous F)
    (ef : ∀ z, f (TimeGroup.map q.proj z) = F z)
    (eg : ∀ z, g (TimeGroup.map q.proj z) = G z) :
    ∃ U, Caps f g U ∧ U.fee (x.contactOn q.proj) ≤ ENNReal.ofReal d := by
  obtain ⟨C,hc,hcap⟩ := hs
  have cd : Continuous f.dual := by
    have e : (f.dual : _ → ℝ) = fun a ↦ f a⁻¹ / scale a :=
      funext (Profile.dual_apply _)
    rw [e]
    exact ((desc_cont hf ef).comp continuous_inv).div continuous_scale scale_ne_zero
  obtain ⟨U,hU⟩ := emerges cd g
  refine ⟨U,fun a z ha hb ↦ ?_,?_⟩
  · have hi : 0 < f.dual a⁻¹ := by
      rw [Profile.dual_apply_inv]
      exact mul_pos (scale_pos _) ha
    simpa [scale_inv, mul_add, mul_comm (g _)] using hU.cover _ _ hi hb
  unfold PlacePt.contactOn mapOffOne Profile.fee
  apply (lintegral_mono' Measure.restrict_le_self le_rfl).trans
  rw [mapOrZero_eq_map (map_continuous (TimeGroup.map q.proj)).measurable.aemeasurable,
    lintegral_map U.measurable.ennreal_ofReal (map_continuous _).measurable]
  apply le_trans _ hc
  apply lintegral_mono_ae
  filter_upwards [x.good_contact.ae_mem] with z hz
  refine ENNReal.ofReal_le_ofReal (hU.least _ _ (C.nonneg _) ?_)
  intro a b e ha hb
  obtain ⟨a, rfl⟩ := map_surjective q.proj_surjective a
  have eb : b = TimeGroup.map q.proj (a⁻¹ * z) := by rw [map_mul,map_inv,← e]; simp
  rw [eb, eg] at hb
  rw [Profile.dual_apply, ← map_inv, ef] at ha
  rw [Profile.dual_apply, ← map_inv, ef, eb, eg, scale_map, ← add_div, div_eq_inv_mul,
    ← scale_inv]
  exact hcap _ _ hz ((div_pos_iff_of_pos_right (scale_pos _)).mp ha) hb

private theorem pull_fiber {q : LieQuotient K} {x : PlacePt K}
    {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [MulAction (TimeGroup q.G) Z] [ContinuousSMul (TimeGroup q.G) Z] {x' : Z}
    (h : GoodContact (stab q.G x') (x.contactOn q.proj))
    (f : Profile q.G) (a : TimeGroup K) :
    f.fiber x' (TimeGroup.map q.proj a • x') = (f.pull q.proj).fiber x (a • x) := by
  have e : stab q.G x' = x.DOn q.proj := by
    apply SetLike.ext
    intro g
    by_cases hg : g = 1
    · subst g; simp
    exact (h.support hg).symm.trans ((x.good_contactOn q.proj).support hg)
  rw [Profile.fiber_smul, Profile.fiber_smul, e]
  have mp := beta_preserving _ (x.surjective_toDOn q.proj) (fun _ ↦ rfl) x.hasPeriod
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable]
  · simp only [Profile.pull_apply,map_mul,PlacePt.coe_toDOn]
    rfl
  · rw [mp.map_eq]
    exact (Profile.integrable_coset ..).1

private theorem descend (q : LieQuotient K) : GuardDescent q where
  cap _ _ hs hf _ := desc_cap _ _ hs hf
  spray f x _ _ _ _ _ x' h hf he hc := by
    obtain ⟨U,E,hero,hu,hE⟩ := h x
    obtain ⟨V,D,hv,huv,hde⟩ := cover_quotient q.proj (desc_cont hf he) he hero
    refine ⟨_,_,hv,?_, fun a ↦ ?_⟩
    · have e : V.fiber x' x' = (V.pull q.proj).fiber x x := by
        simpa using pull_fiber hc V 1
      rw [e]
      exact hu.trans (Profile.fiber_mono x huv x)
    · rw [pull_fiber hc]
      exact le_trans (Profile.fiber_mono x hde _) (hE _)
  plateau f _ _ _ _ _ x _ _ _ hp hd he hf hx := by
    obtain ⟨hp,b,h⟩ := hp
    refine fill (b := b) hp hd he f ?_ hx
    intro a ha
    obtain ⟨a,rfl⟩ := map_surjective q.proj_surjective a
    rw [hf, scale_map]
    exact h a ha

theorem haveGuardDescent : HaveGuardDescent := ⟨descend⟩

end OAI.NumberTheory.Langlands.BlochKato.TP
