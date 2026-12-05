module

public import OAI.GeometricTopology.CompactGraph.SlabGluing
public import OAI.GeometricTopology.TorusReplacement.Markings
public import OAI.DifferentialTopology.Handles.TorusCircles

namespace OAI

@[expose] public section

/-! A parametrized meridian extends across the inner cylinder. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology
open TorusSubdivision

variable {e : OpenSolidTorus → OpenSolidTorus}
def unitCube : Set ProductThreeSpace := closedUnitBall ProductThreeSpace
def innerCylinder : Set ProductThreeSpace := {x|‖x.1‖ ≤ 1/2}
def outerCylinder : Set ProductThreeSpace := {x|1/2 ≤‖x.1‖}
def doublePlaneCoord (x : ProductThreeSpace) : ProductThreeSpace := ((2 : ℝ) • x.1, x.2)
lemma mapsTo_doublePlaneCoord : MapsTo doublePlaneCoord (unitCube ∩ innerCylinder) unitCube := fun _ u =>
  mem_closedBall_zero_iff.mpr (max_le
    (by unfold doublePlaneCoord; dsimp only; rw[norm_smul_of_nonneg (by norm_num)]; linarith [show ‖_‖ ≤ (1 : ℝ)/2 from u.2])
    (max_le_iff.mp (mem_closedBall_zero_iff.mp u.1)).2)

open scoped Classical
def squareDirection (x : Plane) : SquareBoundary :=
    if h : x = 0 then Classical.choice inferInstance else
   boundaryEquivSphere.symm (RadialCoordinates.direction h)
def meridianPoint (x : ProductThreeSpace) : OpenSolidTorus :=
    (rescaleRectangle ‖x.1‖ x.2, squareDirection x.1)

lemma norm_smul_circlePoint {x : Plane} (n : 1/2 ≤ ‖x‖) :‖x‖ • circlePoint
    (squareDirection x) = x := by
 have t := norm_pos_iff.mp ((by norm_num : 0<(1 : ℝ)/2).trans_le n)
 rw[squareDirection, dite_eq_right t]; exact (RadialCoordinates.show_dir t).symm

lemma mapsTo_meridianPoint : MapsTo meridianPoint (unitCube ∩ outerCylinder) solid := fun x u =>
  have h := max_le_iff.mp (mem_closedBall_zero_iff.mp u.1)
  (mem_solid _).mpr (max_le
    (by unfold meridianPoint rescaleRectangle; dsimp; rw[abs_le]; constructor<;>
      linarith [h.1, show 1/2 ≤‖x.1‖ from u.2]) h.2)

lemma continuousOn_meridianPoint : ContinuousOn meridianPoint (unitCube ∩ outerCylinder) := by
 unfold meridianPoint rescaleRectangle
 refine ContinuousOn.prodMk (by fun_prop) ?_
 rw [continuousOn_iff_continuous_domRestrict]
 have n (x :↥(unitCube ∩ outerCylinder)) : 0<‖x.val.1‖ := ((by norm_num : 0<(1 : ℝ)/2).trans_le x.prop.2)
 have d : Continuous fun z :↥(unitCube ∩ outerCylinder) => RadialCoordinates.direction (norm_pos_iff.mp (n z)) := by
    unfold RadialCoordinates.direction; fun_prop (disch := intros; exact (n _).ne')
 refine (boundaryEquivSphere.symm.continuous.comp d).congr ?_
 intro x; symm; exact dite_eq_right (norm_pos_iff.mp (n x))

lemma injOn_meridianPoint : InjOn meridianPoint (unitCube ∩ outerCylinder) := by
 intro x u y v h
 have q :‖x.1‖=‖y.1‖ := by
   have := congr_arg (fun z => z.1.1) h
   dsimp [meridianPoint, rescaleRectangle] at this
   linarith
 refine Prod.ext ?_ (congrArg (fun z => z.1.2) h)
 calc
    x.1 =‖x.1‖ • circlePoint (meridianPoint x).2 := (norm_smul_circlePoint u.2).symm
    _ =‖y.1‖ • circlePoint (meridianPoint y).2 := by rw [q, h]
    _ = y.1 := norm_smul_circlePoint v.2

/-- Fan in the face, off the handles except for the specified one-edge contact. -/
structure MeridianCollar (e : OpenSolidTorus → OpenSolidTorus) where
  collarMap : ProductThreeSpace → OpenSolidTorus
  mapsTo_interior : MapsTo collarMap (closedUnitBall ProductThreeSpace) (interior solid)
  cont : ContinuousOn collarMap (closedUnitBall ProductThreeSpace)
  inj : InjOn collarMap (closedUnitBall ProductThreeSpace)
  agrees_on_face (s) (y : SquareBoundary) :|s| ≤ 1 → collarMap (circlePoint y, s) = e ((-1, s), y)
  intersects_on_face {x w} : x ∈ closedUnitBall ProductThreeSpace → w ∈ solid → collarMap x = e w → w.1.1 = -1

namespace MeridianCollar
variable (p : MeridianCollar e)
lemma agrees_on_overlap {x : ProductThreeSpace} (u : x ∈ unitCube ∩ outerCylinder) (l :‖x.1‖= 1/2) :
   p.collarMap (doublePlaneCoord x) = e (meridianPoint x) := by
 let a := squareDirection x.1
 have m : (2 : ℝ) • x.1 = circlePoint a := calc
    _ = (2 : ℝ) • (‖x.1‖ • circlePoint a) := by rw [show ‖x.1‖ • circlePoint a = x.1 from norm_smul_circlePoint u.2]
    _ = _ := by rw [l]; match_scalars; norm_num
 rw [doublePlaneCoord, m, p.agrees_on_face x.2 a (max_le_iff.mp (mem_closedBall_zero_iff.mp u.1)).2,
   meridianPoint, l]
 congr 2
 exact Prod.ext (by dsimp [rescaleRectangle]; norm_num) rfl

lemma injective_doublePlaneCoord : Injective doublePlaneCoord :=
  (smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0)).prodMap injective_id

lemma injective_across_seam {x y : ProductThreeSpace}
 (u : x ∈ unitCube ∩ innerCylinder) (v : y ∈ unitCube ∩ outerCylinder)
 (h : p.collarMap (doublePlaneCoord x) = e (meridianPoint y)) : x = y := by
 have l :‖y.1‖= 1/2 := by
   have a := p.intersects_on_face (mapsTo_doublePlaneCoord u) (mapsTo_meridianPoint v) h
   dsimp [meridianPoint, rescaleRectangle] at a; linarith
 exact injective_doublePlaneCoord (p.inj (mapsTo_doublePlaneCoord u) (mapsTo_doublePlaneCoord ⟨v.1, l.le⟩) (h.trans (p.agrees_on_overlap v l).symm))

lemma closure_compl_outer_subset : closure outerCylinderᶜ ⊆ innerCylinder :=
    closure_minimal (fun x h => le_of_not_ge (show ¬1/2 ≤ ‖x.1‖ from h))
 (isClosed_le continuous_fst.norm continuous_const)

include p in
theorem exists_coreParametrization (c : ContinuousOn e solid) (i : InjOn e solid)
    (k : MapsTo e solid (interior solid)) : Nonempty (CoreParametrization e) := by

 have z : IsClosed outerCylinder := isClosed_le continuous_const continuous_fst.norm
 have aux {x} : x ∉ outerCylinder → x ∈ innerCylinder := fun a => closure_compl_outer_subset (subset_closure a)
 refine ⟨outerCylinder.piecewise (e ∘ meridianPoint) (p.collarMap ∘ doublePlaneCoord), ?_,?_, ?_,?_⟩
 · exact ContinuousOn.piecewise (fun _ t => (p.agrees_on_overlap ⟨t.1, z.frontier_subset t.2⟩
       (le_antisymm (closure_compl_outer_subset ((frontier_compl outerCylinder).symm ▸ t.2).1) (z.frontier_subset t.2))).symm)
     ((c.comp continuousOn_meridianPoint mapsTo_meridianPoint).mono (inter_subset_inter_right _ (closure_minimal Subset.rfl z)))
     ((p.cont.comp (by unfold doublePlaneCoord; fun_prop) mapsTo_doublePlaneCoord).mono (inter_subset_inter_right _ closure_compl_outer_subset))
 · intro x a y b m
   unfold Set.piecewise at m
   split_ifs at m with u v v
   · exact (i.comp injOn_meridianPoint mapsTo_meridianPoint) ⟨a, u⟩ ⟨b, v⟩ m
   · exact (p.injective_across_seam ⟨b, aux v⟩ ⟨a, u⟩ m.symm).symm
   · exact p.injective_across_seam ⟨a, aux u⟩ ⟨b, v⟩ m
   exact injective_doublePlaneCoord (p.inj (mapsTo_doublePlaneCoord ⟨a, aux u⟩) (mapsTo_doublePlaneCoord ⟨b, aux v⟩) m)
 · intro x a; unfold Set.piecewise; split_ifs with u
   · exact k (mapsTo_meridianPoint ⟨a, u⟩)
   exact p.mapsTo_interior (mapsTo_doublePlaneCoord ⟨a, aux u⟩)

 intro r s a u y
 have rp : 0<r := by linarith [a.1]
 have l :‖r • circlePoint y‖= r := by rw[norm_smul_of_nonneg rp.le, norm_ring, mul_one]
 rw [Set.piecewise, ite_eq_left (show (r • circlePoint y, s) ∈ outerCylinder from a.1.trans_eq l.symm),
       comp_apply, meridianPoint, squareDirection]
 dsimp only
 split_ifs with n
 · exact ((norm_pos_iff.mp (l.symm ▸ rp)) n).elim
 rw [RadialCoordinates.direction_smul n (boundaryEquivSphere y) _ rp.le rfl, boundaryEquivSphere.symm_apply_apply, l]

end MeridianCollar

end GeometricTopology

end

end

end OAI
