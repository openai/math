module

public import OAI.DifferentialTopology.InducedOrientations
public import OAI.DifferentialTopology.Handles.SheetOrientations
public import OAI.DifferentialTopology.Handles.PairIntersections

namespace OAI

@[expose] public section

/-! Pole-chart twoSphere ↔ coordinatePlane, and consistency of signs. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

def planeEquiv : coordinatePlane ≃L[ℝ] euclidean 2 :=
 Classical.choice <| FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [coordinatePlane])

def sphereParam := (splitLastAxis 2).stereographic ∘ planeEquiv
def stereographicCoords := planeEquiv.symm ∘ (splitLastAxis 2).projection

lemma sphereParam_ne_south (y : coordinatePlane) : sphereParam y ≠ south :=
    (splitLastAxis 2).stereographic_ne _
lemma sphereParam_zero : sphereParam 0 = north := by simp [sphereParam, north]
lemma stereographicCoords_leftInverse : LeftInverse stereographicCoords sphereParam :=
  fun _ => by simp[sphereParam, stereographicCoords]
lemma sphereParam_stereographicCoords {x} (h : x ≠ south) : sphereParam
    (stereographicCoords x) = x := by
  simp[sphereParam, stereographicCoords, (splitLastAxis 2).stereographic_projection h]

lemma range_sphereParam : range sphereParam = {south}ᶜ :=
  le_antisymm (range_subset_iff.mpr sphereParam_ne_south)
   fun _ h => ⟨_, sphereParam_stereographicCoords h⟩

lemma inverseGerms_sphereParam (x : coordinatePlane) :
    InverseGerms sphereParam stereographicCoords x :=
 InverseGerms.join
    (show InverseGerms planeEquiv planeEquiv.symm x from
    ⟨⟨by fun_prop, by fun_prop, Eventually.of_forall planeEquiv.symm_apply_apply⟩,
        Eventually.of_forall planeEquiv.apply_symm_apply⟩)
    (OrthogonalSplit.inverseGerms_stereographic ..)
lemma continuous_sphereParam : Continuous sphereParam :=
    continuous_iff_continuousAt.mpr fun _ => (inverseGerms_sphereParam _).smoothAt.continuousAt

lemma stereographicCoords_north : stereographicCoords north = 0 :=
    sphereParam_zero ▸ stereographicCoords_leftInverse 0
lemma localDiffeoAt_stereographicCoords {x} (h : x ≠ south) : LocalDiffeoAt stereographicCoords x :=
 (sphereParam_stereographicCoords h) ▸ (inverseGerms_sphereParam (stereographicCoords x)).flip.localDiffeoAt

lemma tendsto_sphereParam_south : Tendsto sphereParam (cocompact coordinatePlane) (𝓝 south) := by
 apply _root_.tendsto_nhds.mpr
 intro s u i
 exact Filter.mem_of_superset (((u.isClosed_compl.isCompact).image_of_continuousOn
  (f := stereographicCoords)
  (fun x h => (localDiffeoAt_stereographicCoords (x := x) fun e => h (e.symm ▸ i)).smoothAt.continuousAt.continuousWithinAt)).compl_mem_cocompact)
  fun z t => not_not.mp fun l => t ⟨sphereParam z, l, stereographicCoords_leftInverse z⟩

lemma localSign_stereographicCoordinates {f : twoSphere → twoSphere} {z : coordinatePlane}
    (t : LocalDiffeoAt f (sphereParam z)) (w : f (sphereParam z) = north) :
 detSign (differential (stereographicCoords ∘ f ∘ sphereParam) z) = localSign f (sphereParam z) := by
 let b := Orientation.iso planeEquiv
 have h := (inverseGerms_sphereParam z).localDiffeoAt
 have k : LocalDiffeoAt stereographicCoords (f (sphereParam z)) := by rw[w]; exact localDiffeoAt_stereographicCoords north_ne_south
 have i := orientationSign_join b sphereOrientation b (inverseGerms_sphereParam 0).localDiffeoAt ((inverseGerms_sphereParam 0).flip.localDiffeoAt)
 rw[orientationSign_congrNear b b (inverseGerms_sphereParam 0).leftInverseNear, orientationSign_id,
    orientationSign_constant_on b sphereOrientation isPreconnected_univ (fun x _ => (inverseGerms_sphereParam x).localDiffeoAt) (mem_univ 0) (mem_univ z),
    sphereParam_zero] at i
 change detSign (differential (stereographicCoords ∘ f ∘ sphereParam) _) = orientationSign sphereOrientation sphereOrientation f _
 trans orientationSign b b (stereographicCoords ∘ f ∘ sphereParam) z
 · exact (orientationSign_iso planeEquiv ((h.join t).join k)).symm
 rw[orientationSign_join b sphereOrientation b (h.join t) k, orientationSign_join b sphereOrientation sphereOrientation h t,
    comp_apply, w, mul_right_comm,←i, one_mul]

end DifferentialTopology.Handles

end

end

end OAI
