module

public import OAI.NumberTheory.BSD.C07.Profile.LayerLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory Set
open scoped Quaternion

namespace OAI.NumberTheory.BSD
variable {G H : PhaseGroup}

namespace Z

/-- Physical scale quaternion with phase target γ, generalizing `mark`. -/
def scale (γ : G → UQuat) (z : Z G) : ℍ := z.rho • (γ z.g : ℍ)

@[simp] theorem scale_val (z : Z G) : scale (fun g => g) z = z.mark := rfl

@[simp] theorem norm_scale (γ : G → UQuat) (z : Z G) : ‖z.scale γ‖ = z.rho := by
  simp [scale, norm_smul, abs_of_pos z.rho_pos]

@[fun_prop] theorem measurable_scale {γ : G → UQuat} (hγ : Measurable γ) :
    Measurable (scale γ) := by
  unfold scale
  fun_prop

end Z

namespace C07

/-- D₀. Arguments: slope, threshold, log-frequency, age. -/
def coneWeight (l e t u : ℝ) : ℝ := max (e - l * u) 0 / Real.exp t

theorem coneWeight_nonneg (l e t u : ℝ) : 0 ≤ coneWeight l e t u :=
  div_nonneg (le_max_right _ _) (Real.exp_pos _).le

@[fun_prop] theorem continuous_coneWeight {X : Type*} [TopologicalSpace X]
    (l e : ℝ) {t u : X → ℝ} (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun x => coneWeight l e (t x) (u x)) := by
  unfold coneWeight
  fun_prop (disch := simp)

end C07
open C07
namespace LayerLaw

variable (L : LayerLaw G) (B : Box) (l e : ℝ)

/-- Measure on phases after weighting by D₀ on a box. -/
def coneMoment : Measure (Z G) :=
  ((L.μ.restrict (B.region G)).withDensity
    (fun x => ENNReal.ofReal (coneWeight l e x.1.t x.2))).map Prod.fst

instance : IsFiniteMeasure (L.coneMoment B l e) := by
  unfold coneMoment
  refine @Measure.isFiniteMeasure_map _ _ _ _ _ ?_ _
  apply isFiniteMeasure_withDensity
  have h : Bornology.IsBounded (B.region G) :=
    (B.band.isBounded_zone G).prod (Metric.isBounded_Ioo ..)
  have hi : IntegrableOn (fun x : Z G × ℝ => coneWeight l e x.1.t x.2) (B.region G) L.μ :=
    (ContinuousOn.integrableOn_compact h.isCompact_closure
      (by fun_prop)).mono_set subset_closure
  exact hi.lintegral_lt_top.ne

theorem ae_coneMoment : ∀ᵐ z ∂(L.coneMoment B l e), z ∈ B.band.zone G := by
  unfold coneMoment
  refine (ae_map_iff measurable_fst.aemeasurable (B.band.measurableSet_zone G)).mpr ?_
  have h : ∀ᵐ x ∂(L.μ.restrict (B.region G)), x.1 ∈ B.band.zone G :=
    (ae_restrict_mem (B.measurableSet_region G)).mono (fun _ h => h.1)
  exact h.filter_mono (withDensity_absolutelyContinuous ..).ae_le

theorem integrable_coneMoment {E : Type*} [NormedAddCommGroup E]
    {f : Z G → E} (hf : Continuous f) : Integrable f (L.coneMoment B l e) := by
  have h : ∀ᵐ z ∂(L.coneMoment B l e), z ∈ closure (B.band.zone G) :=
    (L.ae_coneMoment ..).mono fun _ hz => subset_closure hz
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact hf.continuousOn.integrableOn_compact (B.band.isBounded_zone G).isCompact_closure

theorem integrable_scale {γ : G → UQuat} (hγ : Measurable γ) :
    Integrable (Z.scale γ) (L.coneMoment B l e) :=
  (L.integrable_coneMoment B l e Z.continuous_rho).mono'
    (Z.measurable_scale hγ).aestronglyMeasurable (.of_forall fun z => (z.norm_scale γ).le)

theorem setIntegral_coneMoment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z G → E} (hf : StronglyMeasurable f)
    {s : Set (Z G)} (hs : MeasurableSet s) :
    ∫ z in s, f z ∂(L.coneMoment B l e) =
      ∫ x in (Prod.fst ⁻¹' s) ∩ B.region G,
        coneWeight l e x.1.t x.2 • f x.1 ∂L.μ := by
  rw [coneMoment, Measure.restrict_map measurable_fst hs,
    integral_map_of_stronglyMeasurable measurable_fst hf, restrict_withDensity (measurable_fst hs),
    Measure.restrict_restrict (measurable_fst hs),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (coneWeight_nonneg ..)]

private theorem withDensity_map_aux {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {g : Y → ENNReal} (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  refine Measure.ext fun s hs => ?_
  rw [withDensity_apply _ hs, Measure.map_apply hf hs, withDensity_apply _ (hf hs),
    Measure.restrict_map hf hs, lintegral_map hg hf]
  rfl

theorem coneMoment_map (f : G → H) (hf : Measurable f) :
    (L.map f hf).coneMoment B l e = (L.coneMoment B l e).map (Z.remap f) := by
  have h := (Z.measurable_remap hf).prodMap (measurable_id (α := ℝ))
  unfold coneMoment map
  dsimp only
  rw [Measure.restrict_map h (B.measurableSet_region H), withDensity_map_aux _ h (by fun_prop),
    Measure.map_map measurable_fst h, Measure.map_map (Z.measurable_remap hf) measurable_fst]
  rfl

end LayerLaw
end OAI.NumberTheory.BSD
