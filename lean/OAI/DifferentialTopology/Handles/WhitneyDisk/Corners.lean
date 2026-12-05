module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.Collars
public import OAI.DifferentialTopology.Handles.TorusCoordinates

/-! Local quadrant coordinates at the two corners of the Whitney bigon. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

def cornerCoordinates (x : complexTwoSpace) : complexTwoSpace :=
  (toComplex (x.1.im-x.1.re^2) x.2.re, toComplex (1-x.1.im) x.2.im)

variable {x : complexTwoSpace}
lemma upperSheet_iff_snd_zero : OnUpperSheet x ↔ (cornerCoordinates x).2 = 0 := by
  simp [OnUpperSheet, cornerCoordinates, Complex.ext_iff]
  intro _; constructor<;>intro <;> linarith
lemma lowerSheet_iff_fst_zero : OnLowerSheet x ↔ (cornerCoordinates x).1 = 0 := by
  simp [OnLowerSheet, cornerCoordinates, Complex.ext_iff, sub_eq_zero]

@[simp] lemma cornerCoordinates_cornerPoint (s) : cornerCoordinates (cornerPoint s) = 0 := by
  ext <;> simp[cornerCoordinates, cornerPoint]
lemma radialDirection_far {z : ℂ} (p : 0<‖z‖) : radialDirection z = 1 ↔ 0<z.re ∧ z.im = 0 := by
  constructor
  · intro e
    nth_rw 1 2 [←scale_radialDirection z]
    rw [e]
    simp [p]
  rintro ⟨a, b⟩
  have : z = z.re • (1 : unitCircle).val := Complex.ext (by simp) (by simp [b])
  rw[this, radialDirection_smul a, radialDirection_at]

lemma rays_iff_mem_openBigon {r : ℝ} (h : cornerCoordinates x ∈ puncturedBidisk r) :
    PositiveRays (cornerCoordinates x) ↔ x ∈ inFirstPlane openBigon := by
 rw [PositiveRays, radialDirection_far h.1.1, radialDirection_far h.2.1]
 simp [mem_inFirstPlane, openBigon, Complex.ext_iff, cornerCoordinates, sub_pos]; tauto

def cornerChart (s : Bool) (z : complexTwoSpace) : complexTwoSpace :=
    (toComplex (endpointSign s * Real.sqrt (1-z.1.re-z.2.re)) (1-z.2.re),
      toComplex z.1.im z.2.im)

@[simp] lemma cornerChart_zero (s) : cornerChart s 0 = cornerPoint s := by simp [cornerChart, cornerPoint]
lemma inverse_chart_at_corner (s) : LeftInverseGerm (cornerChart s) cornerCoordinates 0 := by
   refine ⟨?_, by unfold cornerCoordinates; fun_prop,?_⟩
   · have : 0<1-(0 : complexTwoSpace).1.re-(0 : complexTwoSpace).2.re := by norm_num
     unfold cornerChart; fun_prop (disch := first|assumption|positivity)
   filter_upwards [(by fun_prop : ContinuousAt (fun z : complexTwoSpace => 1-z.1.re-z.2.re) 0).eventually
      (eventually_ge_nhds (b := (0 : ℝ)) (by norm_num))] with z h
   ext<;>simp[cornerChart, cornerCoordinates, mul_pow, Real.sq_sqrt h]

lemma cornerChart_localDiffeoAt (s) : LocalDiffeoAt (cornerChart s) 0 :=
    (inverse_chart_at_corner s).immersionAt.localDiffeoAt_of_dim_eq (by simp)
-- The corner chart is a local diffeomorphism at the intersection.
lemma cornerCoordinates_localDiffeoAt (s) : LocalDiffeoAt cornerCoordinates (cornerPoint s) := by
 rw [←cornerChart_zero]
 exact ((LocalDiffeoAt.id _).congrNear (inverse_chart_at_corner s).leftInverseNear).of_comp_localDiffeoAt (cornerChart_localDiffeoAt s)

lemma eventually_bidisk_subset{U}(h:U∈𝓝 (0:complexTwoSpace)):∀ᶠr in 𝓝[>] 0,puncturedBidisk r⊆U:= by
 obtain ⟨u, w, q⟩ := Metric.mem_nhds_iff.mp h
 filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds w)]
   with r p
 exact fun x h => q (mem_ball_zero_iff.mpr ((show ‖x‖<r by
   rw[Prod.norm_def]
   exact max_lt h.1.2 h.2.2).trans p))

lemma eventually_on_bidisk{P:complexTwoSpace→Prop}(h:∀ᶠx:complexTwoSpace in 𝓝 0,P x):
     ∀ᶠr in 𝓝[>] 0,∀x∈puncturedBidisk r, P x:= (eventually_bidisk_subset h).mono fun _ e _ h=>e h

/-- The interior of the bigon occupies a quadrant near the corner. -/
lemma cornerChart_avoids_sheets (s) {r} (p : 0<r) :
   ∀ᶠd in 𝓝[>] 0,∀z∈puncturedBidisk d,
    ¬OnUpperSheet (cornerChart s z) ∧ ¬OnLowerSheet (cornerChart s z) ∧
    (cornerChart s z ∈ openCollar r ↔ PositiveRays z) ∧
    cornerChart s z ∉ scaledDiskChart r '' attachingCircle := by

 have j : IsClosed (scaledDiskChart r '' zeroSlice closedUnitDisk) :=
   ((isCompact_zeroSlice isCompact_closedUnitDisk).image_of_continuousOn (diffeoOn_scaledDiskChart p _).cont).isClosed
 have y : cornerPoint s ∉ scaledDiskChart r '' zeroSlice closedUnitDisk := by
   rintro ⟨x, _, e⟩
   exact (corner_mem_both_sheets s).1.1.2 (e ▸ scaledDiskChart_fst_mem x)
 filter_upwards [eventually_on_bidisk ((inverse_chart_at_corner s).leftInverseNear.and
    ((cornerChart_localDiffeoAt s).smoothAt.continuousAt.eventually
        (j.isOpen_compl.eventually_mem <| show cornerChart s 0 ∉ _ from (cornerChart_zero s).symm ▸ y)))]
     with d k
 intro z w
 obtain ⟨l, m⟩ := k z w

 have a : cornerCoordinates (cornerChart s z) = z := l
 have t := rays_iff_mem_openBigon (x := cornerChart s z) (r := d) (by rwa [a])
 rw[a] at t
 rw[upperSheet_iff_snd_zero, lowerSheet_iff_fst_zero, a, t]
 refine ⟨norm_pos_iff.mp w.2.1, norm_pos_iff.mp w.1.1,?_, fun w => m ?_⟩
 · rw [openCollar_side, mem_inFirstPlane]
   exact ⟨fun l => ⟨l.2, l.1.2⟩, fun l =>
      ⟨Or.resolve_right (show _ ∨ _ from (scaledDiskChart_closedBigon p).ge ⟨openBigon_closedBigon l.1, l.2⟩) m, l.1⟩⟩
 exact image_mono (t := zeroSlice closedUnitDisk) (fun x h => ⟨mem_closedUnitDisk_iff.mpr (attachingCircle_iff.mp h).1.le, (attachingCircle_iff.mp h).2⟩) w

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
