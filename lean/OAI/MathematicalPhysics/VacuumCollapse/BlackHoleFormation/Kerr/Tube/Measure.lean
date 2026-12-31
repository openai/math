module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Tube.Defs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tube measures

All geometric integrals (including boundary integrals) are couched as integrals on
`V 4` by pushforward, so the same fields and pointwise estimates work across
different integrals.

Here: slice and bulk measures, and Fubini.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Tube

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter MeasureTheory

variable (u : Tube) {T t : ℝ}

def slice (t : ℝ) : Measure (V 4) :=
  (volume.restrict (u.shell t)).map (tx t)

def bulk (T : ℝ) : Measure (V 4) :=
  volume.restrict (u.dom T)

instance (T : ℝ) : IsFiniteMeasure (u.bulk T) :=
  isFiniteMeasure_restrict.mpr u.isCompact_dom.measure_lt_top.ne

instance (t : ℝ) : IsFiniteMeasure (u.slice t) := by
  have : IsFiniteMeasure (volume.restrict (u.shell t)) :=
    isFiniteMeasure_restrict.mpr u.isCompact_shell.measure_lt_top.ne
  unfold slice
  infer_instance

lemma me_txCLE : MeasurableEmbedding (txCLE 3) :=
  (txCLE 3).toHomeomorph.measurableEmbedding

lemma me_tx (t : ℝ) : MeasurableEmbedding (tx (n := 3) t) :=
  me_txCLE.comp (measurableEmbedding_prodMk_left _)

lemma mp_slice (t : ℝ) :
    MeasurePreserving (tx t) (volume.restrict (u.shell t)) (u.slice t) :=
  ⟨(me_tx t).measurable, rfl⟩

lemma ae_slice : ∀ᵐ z ∂u.slice t, z ∈ u.face t :=
  (me_tx t).ae_map_iff.mpr ((ae_restrict_mem u.isCompact_shell.measurableSet).mono
    (fun _ => u.tx_face.mpr))

lemma ae_bulk : ∀ᵐ z ∂u.bulk T, z ∈ u.dom T :=
  ae_restrict_mem u.isCompact_dom.measurableSet

lemma bulk_mono (ht : t ≤ T) : u.bulk t ≤ u.bulk T :=
  Measure.restrict_mono (u.dom_mono ht) le_rfl

section
open SmoothBranching.Extensions
variable {E : Type*} [NormedAddCommGroup E] {f : V 4 → E}

lemma integrable_slice_iff :
    Integrable f (u.slice t) ↔ IntegrableOn (fun y => f (tx t y)) (u.shell t) :=
  (me_tx t).integrable_map_iff

lemma integrable_slice (hf : ContinuousOn f (u.face t)) : Integrable f (u.slice t) :=
  u.integrable_slice_iff.mpr
    ((hf.comp (continuous_const.tx continuous_id).continuousOn (fun _ => u.tx_face.mpr)).integrableOn_compact
      u.isCompact_shell)

lemma integral_slice [NormedSpace ℝ E] (f : V 4 → E) :
    ∫ z, f z ∂u.slice t = ∫ y in u.shell t, f (tx t y) :=
  (me_tx t).integral_map f

lemma integrable_bulk (hf : ContinuousOn f (u.dom T)) : Integrable f (u.bulk T) :=
  hf.integrableOn_compact u.isCompact_dom

end

/-! ## Fubini -/

-- as in Stab.Laser.Core.Wave

lemma volume_tx : MeasurePreserving (txCLE 3) (volume.prod volume) volume := by
  have e : ⇑(txCLE 3).symm = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) := by
    funext y
    change (y 0, sp y) = (y 0, fun i => y ((0 : Fin 4).succAbove i))
    rw [Fin.succAbove_zero]; rfl
  have h : MeasurePreserving (txCLE 3).symm volume volume := by
    rw [e]
    exact volume_preserving_piFinSuccAbove _ _
  exact .symm (txCLE 3).symm.toHomeomorph.toMeasurableEquiv h

def band : Set (ℝ × V 3) := {p | p.2 ∈ u.shell p.1}

lemma measurableSet_band : MeasurableSet u.band := by
  have hr : Continuous (fun p : ℝ × V 3 => rad p.2) := continuous_rad.comp continuous_snd
  exact ((isClosed_le continuous_const hr).inter
    (isClosed_le hr (continuous_const.sub (u.continuous_b.comp continuous_fst)))).measurableSet

lemma mp_bulk (T : ℝ) :
    MeasurePreserving (txCLE 3)
      (((volume.restrict (Icc 0 T)).prod volume).restrict u.band)
      (u.bulk T) := by
  have he : u.band ∩ (Icc 0 T ×ˢ univ) = txCLE 3 ⁻¹' u.dom T := by
    ext ⟨t, y⟩
    exact ((and_congr_right fun _ => and_iff_left trivial).trans and_comm).trans u.tx_dom.symm
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict u.measurableSet_band, he]
  exact volume_tx.restrict_preimage u.isCompact_dom.measurableSet

@[simp] lemma bulk_zero : u.bulk 0 = 0 := by
  rw [← (u.mp_bulk _).map_eq]
  simp

lemma ae_ae_slice {P : V 4 → Prop} (h : ∀ᵐ z ∂u.bulk T, P z) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z ∂u.slice t, P z := by
  rw [← (u.mp_bulk _).map_eq, me_txCLE.ae_map_iff,
    ae_restrict_iff' u.measurableSet_band] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with t ht
  exact (me_tx t).ae_map_iff.mpr ((ae_restrict_iff' u.isCompact_shell.measurableSet).mpr ht)

variable {E : Type*} [NormedAddCommGroup E] {f : V 4 → E}

lemma integrable_band (hf : Integrable f (u.bulk T)) :
    Integrable (u.band.indicator (f ∘ txCLE 3))
      ((volume.restrict (Icc 0 T)).prod volume) :=
  (integrable_indicator_iff u.measurableSet_band).mpr ((u.mp_bulk _).integrable_comp_of_integrable hf)

lemma integrable_slice_ae (hf : Integrable f (u.bulk T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), Integrable f (u.slice t) := by
  filter_upwards [(u.integrable_band hf).prod_right_ae] with t ht
  exact u.integrable_slice_iff.mpr ((integrable_indicator_iff u.isCompact_shell.measurableSet).mp ht)

variable [NormedSpace ℝ E]

lemma integral_band_slice (t : ℝ) :
    ∫ y, u.band.indicator (f ∘ txCLE 3) (t,y) = ∫ z, f z ∂u.slice t := by
  rw [integral_slice, ← integral_indicator u.isCompact_shell.measurableSet]
  rfl

lemma integrable_integral_slice (hf : Integrable f (u.bulk T)) :
    IntegrableOn (fun t => ∫ z, f z ∂u.slice t) (Icc 0 T) :=
  (u.integrable_band hf).integral_prod_left.congr (.of_forall u.integral_band_slice)

lemma integral_bulk (hf : Integrable f (u.bulk T)) :
    ∫ z, f z ∂u.bulk T = ∫ t in Icc 0 T, ∫ z, f z ∂u.slice t := by
  have hm := (u.mp_bulk T).integral_comp me_txCLE f
  change (∫ p, (f ∘ txCLE 3) p ∂_) = _ at hm
  rw [← hm, ← integral_indicator u.measurableSet_band, integral_prod _ (u.integrable_band hf)]
  exact integral_congr_ae (.of_forall u.integral_band_slice)

lemma bulk_restrict (ht : t ≤ T) :
    (u.bulk T).restrict {z | z 0 ≤ t} = u.bulk t := by
  have hm : MeasurableSet {z : V 4 | z 0 ≤ t} :=
    measurableSet_le (measurable_pi_apply _) measurable_const
  have he : {z : V 4 | z 0 ≤ t} ∩ u.dom T = u.dom t :=
    Set.ext fun _ => ⟨fun h => ⟨⟨h.2.1.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, u.dom_mono ht h⟩⟩
  rw [bulk, Measure.restrict_restrict hm, he]
  rfl

/-- Fixed upper bound for the spatial volume. -/
def capVol : ℝ := volume.real {y : V 3 | rad y ≤ 2}

lemma Good.slice_vol {u : Tube} (h : u.Good t) : (u.slice t).real univ ≤ capVol := by
  rw [Measure.real, slice, Measure.map_apply (me_tx t).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  exact ENNReal.toReal_mono (isCompact_rad_le _).measure_lt_top.ne
    (measure_mono (fun _ hy => hy.2.trans (sub_le_self _ (h.b_pos t).le)))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Tube
