module
public import OAI.NumberTheory.BSD.RADCOM.ST.ExcessDefs
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Intensity
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Dense

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.ST

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ ν : Measure α} {ρ : Measure β}
  {f : α → β}

theorem eq_of_le_of_marginal [SigmaFinite ρ] (hm : MeasurePreserving f μ ρ)
    (hn : MeasurePreserving f ν ρ) (h : μ ≤ ν) : μ = ν := by
  let s i := f ⁻¹' spanningSets ρ i
  have hs : ⋃ i, s i = univ := by simp [s, ← preimage_iUnion]
  rw [← restrict_univ (μ := μ), ← restrict_univ (μ := ν), ← hs, restrict_iUnion_congr]
  intro i
  have ht := (measurableSet_spanningSets ρ i).nullMeasurableSet (μ := ρ)
  have : IsFiniteMeasure (μ.restrict (s i)) := ⟨by
    rw [restrict_apply_univ, hm.measure_preimage ht]; exact measure_spanningSets_lt_top ..⟩
  exact Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono (Subset.refl _) h)
    (by rw [restrict_apply_univ, restrict_apply_univ, hm.measure_preimage ht, hn.measure_preimage ht])

theorem locallyFinite_of_marginal [TopologicalSpace α] [TopologicalSpace β]
    [IsLocallyFiniteMeasure ρ] (hf : Continuous f) (hm : MeasurePreserving f μ ρ) :
    IsLocallyFiniteMeasure μ := by
  constructor; intro x
  obtain ⟨s, hs, hs'⟩ := ρ.finiteAt_nhds (f x)
  exact ⟨_, hf.continuousAt hs, lt_of_le_of_lt (hm.measure_preimage_le s) hs'⟩

section graph

variable {G : QGroup}

private abbrev age : Measure ℝ := volume.restrict (Ici 0)

private theorem age_Iio (a : ℝ) : age (Iio a) = ENNReal.ofReal a := by
  rw [age, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ici, Real.volume_Ico, sub_zero]

variable {θ : Measure (Z G)} {L : Measure (Z G × ℝ)}

private def under (L : Measure (Z G × ℝ)) (a : ℝ) : Measure (Z G) :=
  (L.restrict (Prod.snd ⁻¹' Iio a)).map Prod.fst

private theorem under_apply (a : ℝ) {s : Set (Z G)} (hs : MeasurableSet s) :
    under L a s = L (s ×ˢ Iio a) := by
  rw [under, map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
  rfl

private theorem under_marginal
    (hL : MeasurePreserving (fun p : Z G × ℝ => (p.1.t, p.2)) L (volume.prod age)) (a : ℝ) :
    MeasurePreserving Z.t (under L a) (ENNReal.ofReal a • volume) := by
  refine ⟨Z.measurable_t, ?_⟩
  ext s hs
  rw [map_apply Z.measurable_t hs, under_apply _ (Z.measurable_t hs)]
  change L ((fun p : Z G × ℝ => (p.1.t, p.2)) ⁻¹' (s ×ˢ Iio a)) = _
  rw [hL.measure_preimage (hs.prod measurableSet_Iio).nullMeasurableSet, prod_prod,
    age_Iio, Measure.smul_apply, smul_eq_mul, mul_comm]

private theorem under_eq
    (hL : MeasurePreserving (fun p : Z G × ℝ => (p.1.t, p.2)) L (volume.prod age))
    (hθ : MeasurePreserving Z.t θ volume)
    (hdom : ∀ f : Z G → ℝ, Continuous f → HasCompactSupport f → (∀ z, 0 ≤ f z) →
      (∫⁻ z, ENNReal.ofReal (f z) ∂θ) ≤ L {p | p.2 ∈ Ico 0 (f p.1)})
    (a : ℝ) : ENNReal.ofReal a • θ = under L a := by
  let b := Real.toNNReal a
  have hL' : MeasurePreserving Z.t (under L a) (b • volume) := under_marginal hL a
  have hθ' := hθ.smul_measure b
  let := locallyFinite_of_marginal Z.continuous_t hL'
  let := locallyFinite_of_marginal Z.continuous_t hθ'
  apply eq_of_le_of_marginal hθ' hL'
  intro s
  rw [s.measure_eq_iInf_isOpen (under L a)]
  refine le_iInf fun U => le_iInf fun hs => le_iInf fun hU => (measure_mono hs).trans ?_
  rcases le_or_gt a 0 with ha|ha
  · have : b = 0 := Real.toNNReal_of_nonpos ha
    simp [this]
  rw [under_apply _ hU.measurableSet, hU.measure_eq_iSup_isCompact (b • θ)]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨p, hpK, hpU, hpC, hp⟩ :=
    exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
      (disjoint_compl_right.mono_left hKU)

  let f z := a * p z
  calc
    (b • θ) K = ENNReal.ofReal a * θ K := rfl
    _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂θ := by
      rw [← lintegral_indicator_const hK.measurableSet]
      apply lintegral_mono; intro z
      by_cases hz : z ∈ K
      · simp [f, hz, show p z = 1 from hpK hz]
      · simp [hz]
    _ ≤ L {w | w.2 ∈ Ico 0 (f w.1)} :=
      hdom f (continuous_const.mul p.continuous) hpC.mul_left
        (fun z => mul_nonneg ha.le (hp z).1)
    _ ≤ _ := by
      apply measure_mono
      rintro ⟨z,u⟩ ⟨hu, hlt⟩
      change u < a * p z at hlt
      refine ⟨?_, hlt.trans_le (mul_le_of_le_one_right ha.le (hp z).2)⟩
      by_contra hn
      rw [show p z = 0 from hpU hn, mul_zero] at hlt
      exact hlt.not_ge hu

private theorem joint_eq
    (hθ : MeasurePreserving Z.t θ volume)
    (h : ∀ a : ℝ, ENNReal.ofReal a • θ = under L a) :
    L = θ.prod age := by
  let := hθ.sigmaFinite
  let s : age.FiniteSpanningSetsIn (range Iio) := {
    set := fun n => Iio (n : ℝ)
    set_mem := fun _ => mem_range_self _
    finite := fun _ => by rw [age_Iio]; finiteness
    spanning := eq_univ_of_forall fun x => by
      obtain ⟨n,hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n, hn⟩
  }
  symm
  refine Measure.prod_eq_generateFrom MeasurableSpace.generateFrom_measurableSet
    (borel_eq_generateFrom_Iio ℝ).symm MeasurableSpace.isPiSystem_measurableSet isPiSystem_Iio
    θ.toFiniteSpanningSetsIn s ?_
  rintro U hU _ ⟨a,rfl⟩
  rw [← under_apply a hU, ← h, age_Iio, mul_comm]
  rfl

theorem kappa_unique [θ.IsMulLeftInvariant] (hθ : MeasurePreserving Z.t θ volume) :
    θ = kappa G := by
  let := locallyFinite_of_marginal Z.continuous_t hθ
  let c := θ.haarScalarFactor (kappa G)
  have h : θ = c • kappa G := Measure.isMulLeftInvariant_eq_smul θ _
  have hscale : (volume : Measure ℝ) = c • volume := by
    calc
      _ = θ.map Z.t := hθ.map_eq.symm
      _ = (c • kappa G).map Z.t := by rw [← h]
      _ = _ := by rw [Measure.map_smul _ Z.measurable_t.aemeasurable, kappa_time.map_eq]
  have hc : (1 : ℝ≥0∞) = c := by
    simpa using congrArg (fun μ : Measure ℝ => μ (Ico 0 1)) hscale
  have hc' : 1 = c := by exact_mod_cast hc
  exact h.trans (by rw [← hc', one_smul])

/-- Domination of vertical-test integrals by subgraph mass forces both Haar laws. -/
theorem haar_laws
    (hL : MeasurePreserving (fun p : Z G × ℝ => (p.1.t, p.2))
      L (volume.prod (volume.restrict (Ici 0))))
    {σ : Measure (Z G)} (hm : MeasurePreserving Z.t σ volume)
    (hdom : ∀ f : Z G → ℝ, Continuous f → HasCompactSupport f → (∀ z, 0 ≤ f z) →
      ∀ z : Z G, (∫⁻ y, ENNReal.ofReal (f (z*y⁻¹)) ∂σ) ≤ L {p | p.2 ∈ Ico 0 (f p.1)}) :
    L = (kappa G).prod (volume.restrict (Ici 0)) ∧ σ = kappa G := by

  let Θ (z : Z G) := σ.map fun y => z * y⁻¹
  have htime (z) : MeasurePreserving Z.t (Θ z) volume := by
    refine ⟨Z.measurable_t, ?_⟩
    unfold Θ; rw [map_map Z.measurable_t (by fun_prop)]
    exact ((measurePreserving_add_left volume z.t).comp (volume.measurePreserving_neg.comp hm)).map_eq
  have hslice (z) (a : ℝ) : ENNReal.ofReal a • Θ z = under L a := by
    apply under_eq hL (htime z)
    intro f hf hfc hfn
    unfold Θ; rw [lintegral_map (by fun_prop) (by fun_prop)]
    exact hdom f hf hfc hfn z
  have hone (z) : Θ z = under L 1 := by simpa using hslice z 1
  have : (Θ 1).IsMulLeftInvariant := by
    constructor; intro z
    calc
      _ = Θ z := by simp [Θ, map_map (measurable_const_mul z) measurable_inv, Function.comp_def]
      _ = Θ 1 := (hone z).trans (hone 1).symm
  have k := kappa_unique (htime 1)
  refine ⟨k ▸ joint_eq (htime 1) (hslice 1), ?_⟩
  calc
    σ = (Θ 1).map (·⁻¹) := by simp [Θ, map_map measurable_inv measurable_inv]
    _ = kappa G := by rw [k, (kappa G).measurePreserving_inv.map_eq]

end graph

end OAI.NumberTheory.BSD.RADCOM.ST

namespace OAI.NumberTheory.BSD.RADCOM.ST
open Profile

variable {G : QGroup}

lemma exists_profile_mass (G : QGroup) {a : ℝ} (ha : 0 ≤ a) :
    ∃ P : Profile G, Continuous P ∧ P.mass = a := by
  obtain ⟨p, h1, _, hc, hb⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : Z G)))
      isClosed_empty (by simp)
  let P : Profile G := ⟨p, fun z => (hb z).1, p.continuous.measurable,
    bddAbove_of_le _ (fun z => (hb z).2), hc⟩
  have hp : Continuous P := p.continuous
  have hne : P ≠ 0 := by
    have : P 1 = 1 := h1 rfl
    intro h
    simp [h] at this
  have hm : 0 < P.mass := Profile.Lsc.mass_pos hp.lowerSemicontinuous hne
  exact ⟨P.scale (a/P.mass), continuous_const.mul hp, by
    rw [mass_scale_of_nonneg _ (div_nonneg ha hm.le), div_mul_cancel₀ _ hm.ne']⟩

variable {B : EvalBase} {R : Rotation B G} {u : Ultrafilter ℝ}
  {i : Intensity G} {r : ℝ → Profile G → ℝ}

/-- Both laws and full profile-kernel interpolation from propagated annihilation
for one ultrafilter at all positive widths. -/
theorem haar_interpolation
    (marginal : MeasurePreserving Z.t (R.σ u) volume)
    (zero : ∀ w > 0, r w 0 = w)
    (nonneg : ∀ w > 0, ∀ P, 0 ≤ r w P)
    (lip : ∀ w > 0, ∀ P Q, |r w P - r w Q| ≤ i.δ P Q)
    (kill : ∀ w > 0, R.ExcessKill u w (r w)) :
    i = Intensity.haar G ∧ R.σ u = kappa G ∧
    ∀ w > 0, ∀ P, r w P = max (w - P.mass) 0 := by
  have lower (w : ℝ) (hw : 0 < w) (P) : w - i.m P ≤ r w P := by
    have hl := lip w hw 0 P
    rw [i.δ_of_le zero_le, i.m_zero, zero w hw, abs_le] at hl
    linarith
  have bound (P : Profile G) (hp : Continuous P) (z : Z G) :
      (∫ y, P (z / y) ∂(R.σ u)) ≤ i.m P := by
    by_contra! h
    obtain ⟨w, hw, hw'⟩ := exists_between h
    have hw0 := (i.m_nonneg _).trans_lt hw
    exact (kill w hw0 P hp ⟨z, hw'⟩).not_gt
      ((sub_pos.mpr hw).trans_le (lower w hw0 P))
  have laws : i = Intensity.haar G ∧ R.σ u = kappa G := by
    refine And.imp (fun h => Intensity.ext h) id
      (haar_laws i.marginal_preserving marginal ?_)
    intro f hf hc hn z
    let P : Profile G := ⟨f, hn, hf.measurable, (hc.isCompact_range hf).bddAbove, hc⟩
    simp_rw [← div_eq_mul_inv]
    change (∫⁻ y, ENNReal.ofReal (P (z / y)) ∂(R.σ u)) ≤ i.μ P.hypo
    have hInt : Integrable (fun y => P (z / y)) (R.σ u) :=
      (P.pull (Homeomorph.divLeft z)).integrable' _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall (fun y => P.nonneg _))]
    exact (ENNReal.ofReal_le_ofReal (bound P hf z)).trans ENNReal.ofReal_toReal_le

  obtain ⟨rfl, hσ⟩ := laws
  refine ⟨rfl, hσ, ?_⟩
  simp only [Intensity.δ_haar] at lip
  simp only [Intensity.m_haar] at lower
  intro w hw
  have hcont : Continuous (r w) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun P Q => by
      simpa [Real.dist_eq] using lip w hw P Q)).continuous
  change ∀ P, P ∈ {P | r w P = max (w - P.mass) 0}
  suffices {P : Profile G | Continuous P} ⊆ {P | r w P = max (w - P.mass) 0} from
    fun P => closure_minimal this (isClosed_eq hcont
      ((continuous_const.sub continuous_mass).max continuous_const))
      (dense_continuous P)
  intro P hP
  change Continuous P at hP
  refine le_antisymm ?_ (max_le (lower w hw P) (nonneg w hw P))
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  obtain ⟨ham, ha0⟩ := max_lt_iff.mp ha
  obtain ⟨Q, hQ, hm⟩ := exists_profile_mass G ha0.le
  have hexcess : 1 ∈ R.Excess u w (P + Q) := by
    rw [R.mem_excess, hσ, integral_div_left_eq_self]
    change w < (P + Q).mass
    rw [mass_add, hm]
    linarith
  have hl := lip w hw (P+Q) P
  rw [kill w hw (P+Q) (hP.add hQ) ⟨1, hexcess⟩,
    dist_eq_mass_sub_of_le le_self_add, mass_add, hm, abs_le] at hl
  linarith

end OAI.NumberTheory.BSD.RADCOM.ST
