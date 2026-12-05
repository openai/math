module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.Corners
public import OAI.DifferentialTopology.Handles.WhitneyDisk.Rotations

/-! Local models of the two sheets along the arcs of the bigon. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

def realSegment := Set.range (fun t : Icc (-1 : ℝ) 1 => (toComplex t.val 0))
lemma isCompact_realSegment : IsCompact realSegment := isCompact_range (by unfold toComplex; fun_prop)
lemma isPreconnected_realSegment : IsPreconnected realSegment :=
 letI := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Icc (a := (-1 : ℝ)) (b := 1))
 isPreconnected_range (by unfold toComplex; fun_prop)
lemma mem_realSegment {z} : z ∈ realSegment ↔ z.re ∈ Icc (-1 : ℝ) 1 ∧ z.im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t.2, rfl⟩
  exact fun ⟨w, t⟩ => ⟨⟨z.re, w⟩, Complex.ext rfl t.symm⟩

def signedEndpoint (s) := toComplex (endpointSign s) 0

@[simp] lemma re_signedEndpoint (s) : (signedEndpoint s).re = endpointSign s := rfl
@[simp] lemma im_signedEndpoint (s) : (signedEndpoint s).im = 0 := rfl
lemma signedEndpoint_realSegment s : signedEndpoint s ∈ realSegment :=
    mem_realSegment.mpr <| by cases s<;> simp[endpointSign]

def upperChart (x : complexTwoSpace) : complexTwoSpace :=
   (toComplex x.1.re (1-x.2.re), toComplex x.1.im x.2.im)
def upperCoordinates (x : complexTwoSpace) : complexTwoSpace :=
   (toComplex x.1.re x.2.re, toComplex (1-x.1.im) x.2.im)
@[simp] lemma upperCoordinates_upperChart x : upperCoordinates (upperChart x) = x := by simp[upperChart, upperCoordinates]
@[simp] lemma upperChart_upperCoordinates x : upperChart (upperCoordinates x) = x := by simp[upperChart, upperCoordinates]

@[fun_prop] lemma smoothAt_upperChart x : SmoothAt upperChart x := by unfold upperChart; fun_prop
@[fun_prop] lemma smoothAt_upperCoordinates x : SmoothAt upperCoordinates x := by unfold upperCoordinates; fun_prop
lemma inverseGerms_upperChart x : InverseGerms upperChart upperCoordinates x :=
   ⟨⟨smoothAt_upperChart _, smoothAt_upperCoordinates _, Eventually.of_forall upperCoordinates_upperChart⟩, Eventually.of_forall upperChart_upperCoordinates⟩

/-- The two arcs. -/
def segmentImage (p : complexTwoSpace → complexTwoSpace) := (fun x : ℂ => p (x, 0)) '' realSegment

lemma isCompact_segmentImage {p q} (h :∀ x, InverseGerms p q x) : IsCompact (segmentImage p) :=
 isCompact_realSegment.image (((continuous_iff_continuousAt.mpr fun x => (h x).smoothAt.continuousAt).comp (by fun_prop : Continuous fun x : ℂ => (x, (0 : ℂ)))))

@[simp] lemma upperChart_signedEndpoint (s) : upperChart (signedEndpoint s, 0) = cornerPoint s := by simp[upperChart, signedEndpoint, cornerPoint]
@[simp] lemma restoreParabola_signedEndpoint (s) : restoreParabola (signedEndpoint s, 0) = cornerPoint s := by simp[restoreParabola, signedEndpoint, cornerPoint]
@[simp] lemma onUpperSheet_upperChart {x} : OnUpperSheet (upperChart x) ↔ x.2 = 0 := by simp[upperChart, OnUpperSheet, Complex.ext_iff]
@[simp] lemma onLowerSheet_restoreParabola {x} : OnLowerSheet (restoreParabola x) ↔ x.2 = 0 := by simp[onLowerSheet_iff]

lemma onUpperSheet_bigonBoundary : inFirstPlane bigonBoundary ∩
    {z|OnUpperSheet z} = segmentImage upperChart := by
 ext x; constructor

 · rintro ⟨⟨⟨⟨b, _⟩, _⟩, d⟩, ⟨h, _⟩⟩
   exact ⟨toComplex x.1.re 0, mem_realSegment.mpr ⟨⟨by simp; nlinarith, by simp; nlinarith⟩, rfl⟩,
     Prod.ext (Complex.ext rfl (by simp[upperChart, h])) (by simp [upperChart, show x.2 = 0 from d])⟩
 rintro ⟨z, h, rfl⟩
 obtain ⟨⟨m, l⟩, q⟩ := mem_realSegment.mp h
 simp[mem_inFirstPlane, upperChart, OnUpperSheet, q, bigonBoundary, closedBigon, openBigon]
 rw[abs_le]; exact ⟨m, l⟩

lemma onLowerSheet_bigonBoundary : inFirstPlane bigonBoundary ∩
    {z|OnLowerSheet z} = segmentImage restoreParabola := by
 ext x; constructor
 · rintro ⟨⟨⟨⟨b, v⟩, _⟩, d⟩, ⟨h, _⟩⟩
   exact ⟨toComplex x.1.re 0, mem_realSegment.mpr ⟨⟨by simp; nlinarith, by simp; nlinarith⟩, rfl⟩,
     Prod.ext (Complex.ext rfl (by simp[restoreParabola, h])) (by simp [restoreParabola, show x.2 = 0 from d])⟩
 rintro ⟨z, h, rfl⟩
 obtain ⟨⟨m, l⟩, q⟩ := mem_realSegment.mp h
 simp[mem_inFirstPlane, restoreParabola, OnLowerSheet, q, bigonBoundary, closedBigon, openBigon]
 rw[abs_le]; exact ⟨m, l⟩

lemma bigonBoundary_segmentImage :
    inFirstPlane bigonBoundary = segmentImage upperChart ∪ segmentImage restoreParabola := by
 rw[←onUpperSheet_bigonBoundary, ←onLowerSheet_bigonBoundary]
 exact le_antisymm (fun x h => Or.imp (fun i => ⟨h, i⟩) (fun i => ⟨h, i⟩) (boundary_mem_either_sheet h))
    (union_subset inter_subset_left inter_subset_left)

lemma segmentImage_cornerPoint {x} (a : x ∈ segmentImage upperChart)
    (b : x ∈ segmentImage restoreParabola) :∃ s, x = cornerPoint s := by
 rw [←onUpperSheet_bigonBoundary] at a; rw [←onLowerSheet_bigonBoundary] at b
 obtain ⟨t, s⟩ := a.2
 have z := (mem_inFirstPlane.mp b.1).2
 have r : x.1.re^2 = 1 := (show OnLowerSheet x from b.2).1.symm.trans t

 rcases le_total x.1.re 0 with h|h
 · exact ⟨false, Prod.ext (Complex.ext (by simp[cornerPoint, endpointSign]; nlinarith) t) z⟩
 exact ⟨true, Prod.ext (Complex.ext (by simp[cornerPoint, endpointSign]; nlinarith) t) z⟩

-- Charts with specified axes
def signedRootChart (s : Bool) (z : ℂ) : ℂ := toComplex (endpointSign s * Real.sqrt (1-z.re)) z.im
@[simp] lemma signedRootChart_zero s : signedRootChart s 0 = signedEndpoint s := by simp [signedRootChart, signedEndpoint]

lemma signedRootChart_localDiffeoAt (s) : LocalDiffeoAt (signedRootChart s) 0 := by
 have a : 0<1-(0 : ℂ).re := by simp
 refine (show LeftInverseGerm (signedRootChart s) (fun z => toComplex (1-z.re^2) z.im) 0 from
    ⟨by unfold signedRootChart; fun_prop (disch := positivity), by fun_prop,?_⟩).immersionAt.localDiffeoAt_of_dim_eq (by simp)
 filter_upwards[((continuous_const.sub Complex.continuous_re).tendsto 0).eventually
        (eventually_ge_nhds a)] with z t
 change 0 ≤ 1-z.re at t
 simp [signedRootChart, mul_pow, Real.sq_sqrt t]

def straightenCorner (s) := Prod.map (signedRootChart s) (signedRootChart s) ∘ cornerCoordinates
lemma straightenCorner_localDiffeoAt (s) : LocalDiffeoAt (straightenCorner s) (cornerPoint s) :=
 (cornerCoordinates_localDiffeoAt s).join <| by rw [cornerCoordinates_cornerPoint]; exact (signedRootChart_localDiffeoAt s).prodMap (signedRootChart_localDiffeoAt s)

@[simp] lemma straightenCorner_cornerPoint (s) : straightenCorner s (cornerPoint s) = (signedEndpoint s, signedEndpoint s) := by simp [straightenCorner, cornerCoordinates, cornerPoint]

lemma eventual_signedRootChart (s) :
     ∀ᶠz in 𝓝 (signedEndpoint s), signedRootChart s (toComplex (1-z.re^2) z.im)=z:=by
 have l (z : ℂ) (h : 0<endpointSign s*z.re) : toComplex (endpointSign s * |z.re|) z.im = z :=
    Complex.ext (by
       simp
       cases s
       · rw[abs_of_neg]; simp [endpointSign]
         unfold endpointSign at h; norm_num at h; linarith
       rw[abs_of_pos]; simp[endpointSign]; unfold endpointSign at h; norm_num at h; linarith)
       rfl

 filter_upwards[((continuous_const.mul Complex.continuous_re).tendsto (signedEndpoint s)).eventually
        (eventually_gt_nhds <| show 0<endpointSign s * (signedEndpoint s).re by cases s<;>norm_num [endpointSign])]
     with z u
 simpa [signedRootChart, Real.sqrt_sq_eq_abs] using l z u

lemma straightenCorner_upperChart(s) : ∀ᶠz in 𝓝 (signedEndpoint s), straightenCorner s
    (upperChart (z,0))=(z,signedEndpoint s):= by
 filter_upwards [eventual_signedRootChart s] with z h
 simp [straightenCorner, upperChart, cornerCoordinates, h]
lemma straightenCorner_restoreParabola(s) : ∀ᶠz in 𝓝 (signedEndpoint s), straightenCorner s
    (restoreParabola (z,0))=(signedEndpoint s,z):= by
 filter_upwards [eventual_signedRootChart s] with z h
 simp [straightenCorner, restoreParabola, cornerCoordinates, h]

def standardOrientation : Orientation complexTwoSpace complexTwoSpace :=
    (Orientation.std ℂ).prod (.std ℂ)
def realReflection : ℂ→L[ℝ] ℂ:= (-1:ℝ) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)
lemma iso_realReflection : realReflection.IsInvertible :=
   iso_smul (iso_iso _) (by norm_num)
lemma detSign_realReflection : detSign realReflection = -1 := by
 rw [← detSign_conj]
 unfold detSign
 rw [show realReflection.det = _ from
    (LinearMap.det_smul (-1 : ℝ)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).toLinearMap)]
 rw[Complex.finrank_real_complex]; rw [show (-1 : ℝ)^2 = 1 by norm_num, one_mul]

lemma realReflection_localDiffeoAt x : LocalDiffeoAt realReflection x := by
 refine LocalDiffeoAt.of_iso (by fun_prop) ?_
 rw[differential_lin]; exact iso_realReflection

lemma orientationSign_cornerCoordinates :
    orientationSign standardOrientation standardOrientation cornerCoordinates
    (cornerPoint false) = -orientationSign standardOrientation standardOrientation cornerCoordinates
    (cornerPoint true) := by
 let m := Prod.map (⇑realReflection) (@id ℂ)
 have h : (cornerCoordinates ∘ m) = cornerCoordinates := by
   funext x
   simp [cornerCoordinates, m, realReflection]
 have b : m (cornerPoint false) = cornerPoint true := by ext <;> simp [m, realReflection, cornerPoint, endpointSign, Complex.ext_iff]
 have t : LocalDiffeoAt m (cornerPoint false) := (realReflection_localDiffeoAt _).prodMap (LocalDiffeoAt.id _)
 have c : orientationSign standardOrientation standardOrientation m (cornerPoint false) = -1 := by
     have := orientationSign_prod (.std _) (.std _) (.std _) (.std _)
        (realReflection_localDiffeoAt (cornerPoint false).1) (LocalDiffeoAt.id (cornerPoint false).2)
     rw[orientationSign_id, mul_one, orientationSign_flat (realReflection_localDiffeoAt _), differential_lin, detSign_realReflection] at this
     exact this
 rw [← h, orientationSign_join standardOrientation standardOrientation standardOrientation t (by rw[b]; exact cornerCoordinates_localDiffeoAt ..), c, b, h, neg_one_mul]

lemma orientationSign_straightenCorner s :
    orientationSign standardOrientation standardOrientation (straightenCorner s)
    (cornerPoint s) = orientationSign standardOrientation standardOrientation cornerCoordinates
    (cornerPoint s) := by
  rw [straightenCorner, orientationSign_join standardOrientation standardOrientation standardOrientation (cornerCoordinates_localDiffeoAt s)
     (by rw [cornerCoordinates_cornerPoint]; exact (signedRootChart_localDiffeoAt s).prodMap (signedRootChart_localDiffeoAt s)), cornerCoordinates_cornerPoint]
  erw [orientationSign_prod (.std _) (.std _) (.std _) (.std _) (signedRootChart_localDiffeoAt s) (signedRootChart_localDiffeoAt s),
     Int.units_mul_self, mul_one]

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
