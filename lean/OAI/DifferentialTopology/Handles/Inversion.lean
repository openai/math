module

public import OAI.DifferentialTopology.Handles.TorusCharts
public import OAI.DifferentialTopology.DiscreteSources

namespace OAI

@[expose] public section

/-! The radial inversion seam. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

def closedSeamAnnulus : Set ℂ := {x|1/2 ≤‖x‖ ∧ ‖x‖ ≤ 2}
def openSeamAnnulus : Set ℂ := {x|1/2<‖x‖ ∧ ‖x‖<2}

lemma isCompact_closedSeamAnnulus : IsCompact closedSeamAnnulus :=
 (isCompact_closedDisk 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun _ k => closedDisk_mem.mpr k.2)
lemma open_openSeamAnnulus : IsOpen openSeamAnnulus :=
 (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
lemma openSeamAnnulus_closedSeamAnnulus : openSeamAnnulus ⊆ closedSeamAnnulus := fun _ i => ⟨i.1.le, i.2.le⟩
lemma closedSeamAnnulus_ne {x} (i : x ∈ closedSeamAnnulus) : x ≠ 0 := norm_ne_zero_iff.mp <|
    ((by norm_num : (0 : ℝ)<1/2).trans_le i.1).ne'

lemma inversion_mem_closedSeamAnnulus {x} (i : x ∈ closedSeamAnnulus) :
    sphereInversion x ∈ closedSeamAnnulus := by
 have h := norm_pos_iff.mpr (closedSeamAnnulus_ne i)
 exact ⟨by rw[norm_inversion, le_inv_comm₀ (by norm_num) h]; linarith [i.2],
    by rw[norm_inversion, inv_le_comm₀ h (by norm_num)]; linarith [i.1]⟩

lemma inversion_mem_openSeamAnnulus {x} (i : x ∈ openSeamAnnulus) :
    sphereInversion x ∈ openSeamAnnulus := by
 have h := norm_pos_iff.mpr (closedSeamAnnulus_ne (openSeamAnnulus_closedSeamAnnulus i))
 exact ⟨by rw[norm_inversion, lt_inv_comm₀ (by norm_num) h]; linarith [i.2],
    by rw[norm_inversion, inv_lt_comm₀ h (by norm_num)]; linarith [i.1]⟩

lemma overlap_openSeamAnnulus {x : ℂ} (w : x ∈ closedSeamAnnulus) (i : 1/2<‖x‖)
    (j : 1/2<‖sphereInversion x‖) : x ∈ openSeamAnnulus := by
 rw [norm_inversion, lt_inv_comm₀ (by norm_num) (norm_pos_iff.mpr (closedSeamAnnulus_ne w))] at j
 exact ⟨i, by linarith⟩

lemma unitCircle_subset_openSeamAnnulus : unitCircleSet ⊆ openSeamAnnulus := by
 intro x m
 exact ⟨by rw [mem_unitCircleSet.mp m]; norm_num, by rw[mem_unitCircleSet.mp m]; norm_num⟩
lemma inversion_eq_on_circle {x : ℂ} (m : x ∈ unitCircleSet) :
    sphereInversion x = x := by simp [sphereInversion, mem_unitCircleSet.mp m]

lemma orientationSign_inversion {x : ℂ} (w : x ≠ 0) : orientationSign (.std ℂ)
    (.std ℂ) sphereInversion x = -1 := by
 have e:splitSphere.reflect.stereographic ∘ sphereInversion=ᶠ[𝓝 x]splitSphere.stereographic :=
    (eventually_ne_nhds w).mono fun _ u => splitSphere.reflect_stereographic u
 have a := orientationSign_join (.std ℂ) (.std ℂ) modelOrientation (inverseGerms_inversion w).localDiffeoAt (splitSphere.reflect.inverseGerms_stereographic _).localDiffeoAt
 rw[orientationSign_congrNear _ _ e, modelOrientation, splitSphere.orientationSign_stereographic, splitSphere.orientationSign_reflect_stereographic] at a
 exact mul_right_cancel (a.symm.trans (Int.units_mul_self _).symm)

/-- Matching on the radial inversion seam. -/
def SeamRelation (p : ScaledDisk) (v : modelSphere) (h : twoTorus) : Prop :=
   ∃ x ∈ closedSeamAnnulus, splitSphere.stereographic (p.parametrize x) = v ∧ diskInTorus (sphereInversion x) = h

lemma seamRelation_graph (p) : IsCompact {t : modelSphere × twoTorus | SeamRelation p t.1 t.2} := by
 have i : {t : modelSphere × twoTorus | SeamRelation p t.1 t.2} =
    (fun x => (splitSphere.stereographic (p.parametrize x), diskInTorus (sphereInversion x))) '' closedSeamAnnulus := by
   ext z; simp only [SeamRelation, mem_ofPred_eq, mem_image, Prod.ext_iff]
 rw[i]
 exact isCompact_closedSeamAnnulus.image_of_continuousOn (fun _ j =>
   (show SmoothAt (fun x => (splitSphere.stereographic (p.parametrize x), diskInTorus (sphereInversion x))) _ by fun_prop (disch := exact closedSeamAnnulus_ne j)).continuousAt.continuousWithinAt)

lemma exists_local_seam_transition (p : ScaledDisk) {x : ℂ} (w : x ∈ openSeamAnnulus) :
   ∃ f : modelSphere → twoTorus, LocalDiffeoAt f (splitSphere.stereographic (p.parametrize x)) ∧ orientationSign modelOrientation torusOrientation f (splitSphere.stereographic (p.parametrize x)) = 1 ∧
      f (splitSphere.stereographic (p.parametrize x))=diskInTorus (sphereInversion x) ∧ ∀ᶠ v in 𝓝 (splitSphere.stereographic (p.parametrize x)), SeamRelation p v (f v):=by
 let g := p.inverse.parametrize ∘ splitSphere.projection
 let v := splitSphere.stereographic (p.parametrize x)
 have e : g v = x := by simp [g, v]
 have j := (p.inverseGerms x).join (splitSphere.inverseGerms_stereographic (p.parametrize x))

 have a : LocalDiffeoAt g v := j.flip.localDiffeoAt
 have b := (inverseGerms_inversion (closedSeamAnnulus_ne (openSeamAnnulus_closedSeamAnnulus w))).localDiffeoAt.join (localDiffeoAt_diskInTorus _)
 have i : orientationSign modelOrientation (.std ℂ) g v = 1 :=
    (j.orientationSign_eq_inv (b :=.std ℂ) (c := modelOrientation)).symm.trans <|
       (orientationSign_join _ (.std ℂ) _ (p.diffeo.localDiffeoAt x) (splitSphere.inverseGerms_stereographic _).localDiffeoAt).trans <| by
          rw [p.parametrize_orientationSign, modelOrientation, splitSphere.orientationSign_stereographic, mul_one]
 refine ⟨(diskInTorus ∘ sphereInversion) ∘ g, a.join (e.symm ▸ b),?_,?_,?_⟩
 · rw[orientationSign_join _ (.std ℂ) _ a (e.symm ▸ b), i, one_mul, e,
        orientationSign_join _ (.std ℂ) _ (inverseGerms_inversion (closedSeamAnnulus_ne (openSeamAnnulus_closedSeamAnnulus w))).localDiffeoAt (localDiffeoAt_diskInTorus _),
        orientationSign_diskInTorus, orientationSign_inversion (closedSeamAnnulus_ne (openSeamAnnulus_closedSeamAnnulus w))]
   simp
 · change diskInTorus (sphereInversion (g v)) = _
   rw[e]
 filter_upwards [j.rightInverseNear, a.smoothAt.continuousAt.eventually (open_openSeamAnnulus.eventually_mem (e.symm ▸ w))] with z t k
 exact ⟨_, openSeamAnnulus_closedSeamAnnulus k, t, rfl⟩

lemma HandleSites.exists_seam_parametrization (C : HandleSites) {p : ScaledDisk}
    {v : modelSphere} {t : twoTorus}
    (m : p ∈ C.sites) (a : v ∈ C.sphereChartSource) (b : t ∈ torusChartSource)
    (h : SeamRelation p v t) :
    ∃ x ∈ openSeamAnnulus, splitSphere.stereographic (p.parametrize x) = v ∧ diskInTorus (sphereInversion x) = t := by
 obtain ⟨x, i, rfl, rfl⟩ := h
 exact ⟨x, overlap_openSeamAnnulus i
    ((C.mem_planeChartSource_iff m i.2).mp (C.sphereChartSource_stereographic.mp a))
    ((open_diskInTorus (inversion_mem_closedSeamAnnulus i).2).mp b), rfl, rfl⟩

lemma HandleSites.oriented_gluing_rule (C : HandleSites) {p : ScaledDisk}
   (m : p ∈ C.sites) :
   OrientedGluing.LocalRule modelOrientation torusOrientation C.sphereChartSource torusChartSource (SeamRelation p) where
 transition {_ _} a b h := by
   obtain ⟨x, n, rfl, rfl⟩ := C.exists_seam_parametrization m a b h
   exact exists_local_seam_transition _ n
 separated {_ _} _ _ h := (seamRelation_graph p).isClosed.compl_mem_nhds h

end DifferentialTopology.Handles

end

end

end OAI
