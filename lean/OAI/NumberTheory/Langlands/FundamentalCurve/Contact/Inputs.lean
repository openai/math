module

public import OAI.NumberTheory.Langlands.ContactSetup
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Hypotheses
public import OAI.NumberTheory.Langlands.ContactMarginal
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Translation
import OAI.NumberTheory.Langlands.TimeGroup.Central

/-! Inputs to slit laws from the contact setup. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open Langlands

open _root_.MeasureTheory Set LocalLaw

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
  (x : PlacePt K) (q : K →ₜ* G)

private lemma far [ContactMarginal K] :
    letI := x.setupOn q; FarLaw (x.DOn q) :=
  fun _f hf hc =>
    (translates (x.good_contactOn q) (x.hasPeriod_DOn q) (x.marginalOn q)).tendsto_translate hf hc

private lemma compact :
    letI := x.setupOn q; IsCompactLie (kerTime (x.DOn q)) := by
  let := x.setupOn q
  let S := kerTime (x.DOn q)
  let u : S →* G := ((MonoidHom.snd _ _).comp (x.DOn q).toSubgroup.subtype).comp S.subtype
  have : IsLie S := IsLie.of_injective u
    (show Continuous (fun z : S => z.val.val.2) by fun_prop)
    (fun z y h => Subtype.ext (Subtype.ext (Prod.ext
      (show time z.val = time y.val by
        rw [(mem_kerTime _).mp z.2, (mem_kerTime _).mp y.2]) h)))
  exact IsLie.isCompactLie S

public lemma finiteHyp [ContactMarginal K] (hp : 0 < x.rational.period) :
    letI := x.setupOn q; FiniteHyp (x.DOn q) := by
  let := x.setupOn q
  have h := x.hasPeriod_DOn q
  refine ⟨compact x q, TimeGroup.exists_center_pos _ ?_, hp, ?_,
    h.beta_time_singleton hp (h.mem_grid 1), far x q⟩
  · obtain ⟨d,hd⟩ := h.range_tau.ge (TimeGroup.grid_mem _)
    exact ⟨d, hd.symm ▸ hp⟩
  · refine h.range_tau.trans ?_
    rw [TimeGroup.grid_pos hp]
    change _ = (AddSubgroup.zmultiples x.rational.period : Set ℝ)
    ext t
    simp [AddSubgroup.mem_zmultiples_iff]

private lemma reversal :
    letI := x.setupOn q
    ∀ f : x.DOn q → ℝ, TestOn {1}ᶜ f →
      ∫ u, scale u⁻¹ * f u⁻¹ ∂lam = ∫ u, f u ∂lam := by
  let := x.setupOn q
  intro f hf
  have hm : (lam (D := (x.DOn q))).map Inv.inv =
      lam.withDensity (fun u => ENNReal.ofReal ((scale u)⁻¹)) :=
    (x.good_contactOn q).inv_onSubgroup
  rw [← integral_map (f := fun u => scale u * f u) measurable_inv.aemeasurable
        (continuous_scale.mul hf.continuous).aestronglyMeasurable, hm,
      integral_withDensity_eq_integral_toReal_smul (f := fun u => ENNReal.ofReal ((scale u)⁻¹))
        continuous_scale.measurable.inv.ennreal_ofReal
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (scale_pos _).le),
    smul_eq_mul, inv_mul_cancel_left₀ (scale_pos _).ne']

public lemma realHyp [ContactMarginal K] (hp : x.rational.period = 0)
    (H : OpenSubgroup K)
    (hm : ((x.contact.restrict {z | z.2 ∈ H}).map (fun z => z.1.toAdd)).restrict (Ioi 0)
      = TimeGroup.plusMarginal)
    (hq : Function.Surjective q)
    (hle : ∀ g, q g = 1 → g ∈ H) :
    letI := x.setupOn q; RealHyp (x.DOn q) := by
  let := x.setupOn q
  have h := x.hasPeriod_DOn q
  rw [hp] at h
  refine ⟨reversal x q, compact x q, TimeGroup.exists_center_line _
    (range_eq_univ.mp (h.range_tau.trans TimeGroup.grid_zero)), hp,
    h.beta_time_zero, far x q, ?_⟩
  let J := H.toSubgroup.map q.toMonoidHom
  have he : q ⁻¹' (J : Set G) = H := by
    ext g
    constructor
    · rintro ⟨u,hu,hg⟩
      change q u = q g at hg
      simpa using H.mul_mem hu (hle (u⁻¹*g) (by simp [hg]))
    · exact fun hg => ⟨g,hg,rfl⟩
  have hq' : Topology.IsQuotientMap q :=
    q.continuous.isClosedMap.isQuotientMap q.continuous hq
  have ho : IsOpen (J : Set G) :=
    hq'.isOpen_preimage.mp (he.symm ▸ H.isOpen)
  refine ⟨J.comap ((MonoidHom.snd ..).comp (x.DOn q).toSubgroup.subtype),
    ho.preimage (continuous_subtype_val.snd), ?_⟩
  change _ = TimeGroup.plusMarginal
  rw [← hm]
  ext s hs
  let T := {z : TimeGroup G | z.1.toAdd ∈ s ∩ Ioi 0} ∩ {z | z.2 ∈ J}
  have hs' := hs.inter (measurableSet_Ioi (a := (0:ℝ)))
  have hT : MeasurableSet T := (continuous_fst.toAdd.measurable hs').inter
    (measurable_snd ho.measurableSet)
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
      Measure.map_apply continuous_time.measurable hs',
      Measure.map_apply continuous_fst.toAdd.measurable hs',
      Measure.restrict_apply (continuous_time.measurable hs'),
      Measure.restrict_apply (continuous_fst.toAdd.measurable hs')]
  change (x.setupOn q).lam (Subtype.val ⁻¹' T) = _
  rw [(x.preserving_lamOn q).measure_preimage hT.nullMeasurableSet, PlacePt.contactOn,
      mapOffOne_apply (by fun_prop) hT (fun h => lt_irrefl (0:ℝ) h.1.2)]
  change x.contact (_ ∩ Prod.snd ⁻¹' (q ⁻¹' (J : Set G))) = _
  rw [he]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact
