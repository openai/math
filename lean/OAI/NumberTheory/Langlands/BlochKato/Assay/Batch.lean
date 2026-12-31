module

public import OAI.NumberTheory.Langlands.BlochKato.Assay.Criterion
public import OAI.NumberTheory.Langlands.BlochKato.Assay.SceneFit
public import OAI.NumberTheory.Langlands.BlochKato.Assay.Ribbon

/-! # Differentiating batches of response records -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Assay

open EN Lab TimeGroup Filter _root_.MeasureTheory UFrame
open scoped RealInnerProductSpace

variable {I V : Type} {G : I → Type}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (U : UFrame I) (E : ∀ i, Engine (B i)) {L : Bool → Lottery}
  (p : ∀ i, Pad (E i).remote (A i) L)
  (c : ∀ i, Chart (E i).X (A i) V)
  (W : ∀ i, Logbook (G i) L V) (S : Scene) (C : ℝ)

/-- Multi-stage fit data. -/
structure Batch : Prop where
  records : Records U E p c W S
  entry : ∀ᶠ i in U.f, Entry (E i) (p i) (W i) S C

namespace Batch

open Analysis.Langlands

variable {U E p c W S C}
variable [FiniteDimensional ℝ V]
variable (h : Batch U E p c W S C)
include h

section
variable {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {w : ∀ i, Ω i → ℝ}

lemma rel (hm : U.Thick μ) (hw : U.Tame μ w) {r}
    (hr : U.Slide μ (fun i => kappa (G i)) r) :
    Patch U μ
      (fun i x z => w i z * (E i).Jrel (p i).rel ((c i).pt x) (r i z))
      (fun i x z => w i z * ⟪(W i).rel (r i z), x⟫) := by
  refine Patch.rates hm hw (h.records.rel.slide hr) (fun x => ?_)
  filter_upwards [h.entry, hr.qmp, hw.integrable hm] with i hi hr hw
  exact (hi.rel.pull hr).integrable_mul hw _

lemma axis (j k q) (hm : U.Thick μ) (hw : U.Tame μ w) {r}
    (hr : U.Slide μ (fun i => phaseMeasure (G i) q) r) :
    Patch U μ
      (fun i x z => w i z * (E i).Jaxis j ((p i).axis j k) ((c i).pt x) q (r i z))
      (fun i x z => w i z * ⟪(W i).axis j k q (r i z), x⟫) := by
  refine Patch.rates hm hw ((h.records.axis j k q).slide hr) (fun x => ?_)
  filter_upwards [h.entry, hr.qmp, hw.integrable hm] with i hi hr hw
  exact ((hi.axis j k q).pull hr).integrable_mul hw _

end

private lemma axis_ribbon (j k q) :
    Ribbon U
      (fun i x => ∫ z, (E i).Jaxis j ((p i).axis j k) ((c i).pt x) q z ∂phaseMeasure (G i) q)
      (fun i x => ∫ z, ⟪(W i).axis j k q z, x⟫ ∂phaseMeasure (G i) q) := by
  let m i := phaseMeasure (G i) q
  have hr : U.Slide m m (fun _ => id) :=
    .of_map_le 1 (Eventually.of_forall fun _ => ⟨measurable_id,
      by rw [Measure.map_id, ENNReal.coe_one, one_smul]⟩)
  simpa only [id_eq, one_mul] using
    (h.axis j k q (thick_axis U G q) (Tame.const 1) hr).ribbon

lemma ribbon (j) :
    Ribbon U (fun i x => (E i).ordinary (p i).plan j ((c i).pt x))
      (fun i x => (W i).ordinary j x) := by
  have tame : U.Tame (fun i => S.μ (G i)) (fun i => Scene.coeff j) := by
    refine ⟨⟨Set.Icc (-S.cap) S.cap,isCompact_Icc,Eventually.of_forall fun i => ?_⟩,
      Eventually.of_forall fun _ => (Scene.coeff_meas _ j).aestronglyMeasurable⟩
    exact (ae_restrict_mem (S.meas (G i))).mono fun _ hz => abs_le.mp (S.coeff_bound j hz)
  have re := (h.rel (S.thick U G) tame (S.slide U G)).ribbon
  have ax := Ribbon.avg (L j) fun k => Ribbon.sum S.primes (h.axis_ribbon j k)
  refine (re.add ax).congr (fun x => h.entry.mono fun i hi => (hi.read j _).symm)
    (fun x => h.entry.mono fun i hi => ?_)
  simp only [id_eq, Logbook.ordinary]
  congr 1
  · exact S.integral_band _ (fun z hz => by rw [(hi.fits.rel _ hz).2, inner_zero_left, mul_zero])
  refine (L j).avg_congr fun k => Eq.symm (finsum_eq_finsetSum_of_support_subset _ (fun q ne => ?_))
  by_contra hq
  exact ne (by simp [(hi.fits.axis j k q hq).2])

lemma logs : Logs U E p c W := by
  have hr := h.ribbon
  unfold Ribbon at hr
  exact ⟨fun j => (hr j).choose, ⟨⟨_,h.entry.mono fun _ hi => hi.lip⟩, fun j => (hr j).choose_spec.1⟩,
    fun j => (hr j).choose_spec.2⟩


lemma spectral {f : ∀ i, Age (G i)} (hf : ∀ᶠ i in U.f, (B i).score.Test (f i))
    (hk : ∃ d, ∀ᶠ i in U.f, S.KBound (B i) d (f i)) :
    Ribbon U (fun i x => (E i).spectral (p i).rel (f i) ((c i).pt x))
      (fun i x => (W i).spectral (B i) (f i) x) := by
  obtain ⟨d,hk⟩ := hk
  let m i := S.μ (G i)
  have K : U.Tame m (fun i => (B i).score.K (f i)) := by
    refine ⟨⟨Set.Icc (-d) d,isCompact_Icc,hk.mono fun i hi =>
      (ae_restrict_mem (S.meas _)).mono fun _ hz => abs_le.mp (hi _ hz)⟩, hf.mono fun i hi => ?_⟩
    rw [Age.Score.K, dite_eq_left hi]
    exact hi.choose_spec.continuous.aestronglyMeasurable
  have rt : U.Tame m (fun _ => Age.rt) := by
    refine ⟨⟨Set.Icc 0 (Real.exp (S.right / 2)),isCompact_Icc,Eventually.of_forall fun i =>
      (ae_restrict_mem (S.meas _)).mono fun z hz => ⟨(Real.exp_pos _).le,
        Real.exp_le_exp.mpr (by gcongr; exact hz.2)⟩⟩, Eventually.of_forall fun i => ?_⟩

    exact (((show Measurable (fun z : TimeGroup (G i) => z.1.toAdd) from measurable_fst).div_const
      2).exp).aestronglyMeasurable
  refine (h.rel (S.thick U G) (rt.mul K) (S.slide U G)).ribbon.congr
    (fun x => h.entry.mono fun i hi => ?_) (fun x => h.entry.mono fun i hi => ?_)
  · simp only [id_eq, Engine.spectral]
    rw [S.integral_band _ (fun z hz => by rw [hi.off _ hz, mul_zero])]
    simp only [mul_right_comm (Age.rt _) ((B i).score.K _ _)]
  · simp only [id_eq, Logbook.spectral]
    rw [S.integral_band _ (fun z hz => by rw [(hi.fits.rel _ hz).2, inner_zero_left, mul_zero])]
    simp only [mul_right_comm (Age.rt _) ((B i).score.K _ _)]

end Batch
end OAI.NumberTheory.Langlands.BlochKato.Assay
