import OAI.Geometry.DifferentialTopology.Surgery.TorusCurves
import OAI.Geometry.DiskEmbedding.ModelTorus
import OAI.Geometry.DiskEmbedding.TorusMarkings

/-!
A meridian cap supplies the framed meridian of an inner torus. The cubical model gives such
caps for both exits.
-/

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication

variable {e : TorusChart→TorusChart}

private def unitCylinder : Set OAI.Topology.Cell.Space3 := Topology.Cell.unitBox Topology.Cell.Space3

private def innerCylinder : Set OAI.Topology.Cell.Space3:= {x|‖x.1‖≤1/2}

private def outerShell : Set OAI.Topology.Cell.Space3:= {x|1/2≤‖x.1‖}

private def doubleRadius (x : Topology.Cell.Space3) : OAI.Topology.Cell.Space3 := ((2 : ℝ)•x.1, x.2)

private lemma doubleRadius_mapsTo :
    MapsTo doubleRadius (unitCylinder∩innerCylinder) unitCylinder := fun _ u =>
  mem_closedBall_zero_iff.mpr (max_le
    (by unfold doubleRadius;dsimp only; rw[norm_smul_of_nonneg (by norm_num)];linarith [show ‖_‖ ≤ (1 : ℝ)/2 from u.2])
    (max_le_iff.mp (mem_closedBall_zero_iff.mp u.1)).2)

open scoped Classical

private def radialDirection (x : Topology.Cell.Plane) : Topology.Cell.SquareCircle :=
  if h : x = 0 then Classical.choice inferInstance else
   squareSphereHomeo.symm (Topology.Cell.RadialHomeomorphism.dir h)

private def collarCoord (x : Topology.Cell.Space3) : TorusChart :=
  (leftCollarPoint ‖x.1‖ x.2, radialDirection x.1)

private lemma radius_smul_direction {x : Topology.Cell.Plane} (n : 1/2 ≤ ‖x‖) :
    ‖x‖•circleVec (radialDirection x) = x := by
 have t := norm_pos_iff.mp ((by norm_num : 0 < (1 : ℝ)/2).trans_le n)
 rw[radialDirection, dite_eq_right t]; exact (Topology.Cell.RadialHomeomorphism.norm_smul_dir t).symm

private lemma collarCoord_mapsTo :
    MapsTo collarCoord (unitCylinder∩outerShell) solidTorus := fun x u =>
  have h := max_le_iff.mp (mem_closedBall_zero_iff.mp u.1)
  (mem_solidTorus _).mpr (max_le
    (by unfold collarCoord leftCollarPoint;dsimp; rw[abs_le];constructor<;>
      linarith [h.1, show 1/2 ≤ ‖x.1‖ from u.2]) h.2)

private lemma continuousOn_collarCoord : ContinuousOn collarCoord (unitCylinder∩outerShell) := by
 unfold collarCoord leftCollarPoint
 refine ContinuousOn.prodMk (by fun_prop) ?_
 rw [continuousOn_iff_continuous_domRestrict]
 have n (x:↥(unitCylinder∩outerShell)) : 0 < ‖x.val.1‖ :=
   ((by norm_num : 0 < (1 : ℝ)/2).trans_le x.prop.2)
 have d :
     Continuous fun z:↥(unitCylinder∩ outerShell) => Topology.Cell.RadialHomeomorphism.dir
       (norm_pos_iff.mp (n z)) := by
    unfold Topology.Cell.RadialHomeomorphism.dir; fun_prop (disch := intros; exact (n _).ne')
 refine (squareSphereHomeo.symm.continuous.comp d).congr ?_
 intro x;symm;exact dite_eq_right (norm_pos_iff.mp (n x))

private lemma injOn_collarCoord : InjOn collarCoord (unitCylinder ∩ outerShell) := by
 intro x u y v h
 have q : ‖x.1‖ = ‖y.1‖ := by
   have := congr_arg (fun z => z.1.1) h
   dsimp [collarCoord, leftCollarPoint] at this
   linarith
 refine Prod.ext ?_ (congrArg (fun z => z.1.2) h)
 calc
    x.1 = ‖x.1‖•circleVec (collarCoord x).2 := (radius_smul_direction u.2).symm
    _ =‖y.1‖•circleVec (collarCoord y).2:=by rw [q,h]
    _ = y.1 := radius_smul_direction v.2

/-- A family of disks bounded by the circles over the left edge of the inner torus. -/
structure MeridianCap (e : TorusChart→TorusChart) where
  capMap : Topology.Cell.Space3→TorusChart
  mapsTo : MapsTo capMap (Topology.Cell.unitBox Topology.Cell.Space3) (interior solidTorus)
  cont : ContinuousOn capMap (Topology.Cell.unitBox Topology.Cell.Space3)
  inj : InjOn capMap (Topology.Cell.unitBox Topology.Cell.Space3)
  boundary_eq (s)(y:Topology.Cell.SquareCircle):|s|≤1→capMap (circleVec y,s)=e ((-1,s),y)
  meets_left {x w} : x ∈ Topology.Cell.unitBox Topology.Cell.Space3→w ∈ solidTorus→capMap x = e w→w.1.1 = -1

namespace MeridianCap
variable (p : MeridianCap e)

private lemma cap_matches_collar {x : Topology.Cell.Space3} (u : x ∈ unitCylinder∩outerShell)
    (l : ‖x.1‖ = 1/2) :
   p.capMap (doubleRadius x) = e (collarCoord x) := by
 let a := radialDirection x.1
 have m: (2:ℝ)•x.1=circleVec a:= calc
    _ = (2:ℝ)• (‖x.1‖• circleVec a):=by rw [show ‖x.1‖• circleVec a=x.1 from radius_smul_direction u.2]
    _ = _ := by rw [l];match_scalars;norm_num
 rw [doubleRadius, m, p.boundary_eq x.2 a (max_le_iff.mp (mem_closedBall_zero_iff.mp u.1)).2,
   collarCoord, l]
 congr 2
 exact Prod.ext (by dsimp [leftCollarPoint];norm_num) rfl

private lemma injective_doubleRadius : Injective doubleRadius :=
  (smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0)).prodMap injective_id

private lemma inj_across_seam {x y : Topology.Cell.Space3}
 (u : x ∈ unitCylinder∩innerCylinder)(v : y ∈ unitCylinder∩outerShell)
 (h : p.capMap (doubleRadius x) = e (collarCoord y)) : x = y := by
 have l : ‖y.1‖ = 1/2 := by
   have a := p.meets_left (doubleRadius_mapsTo u) (collarCoord_mapsTo v) h
   dsimp [collarCoord, leftCollarPoint] at a; linarith
 exact injective_doubleRadius (p.inj (doubleRadius_mapsTo u) (doubleRadius_mapsTo ⟨v.1, l.le⟩)
     (h.trans (p.cap_matches_collar v l).symm))

private lemma closed_inner_subset : closure outerShellᶜ ⊆ innerCylinder :=
  closure_minimal (fun x h => le_of_not_ge (show ¬1/2 ≤ ‖x.1‖ from h))
 (isClosed_le continuous_fst.norm continuous_const)

include p in
theorem exists_framedMeridian (c : ContinuousOn e solidTorus) (i : InjOn e solidTorus)
    (k : MapsTo e solidTorus (interior solidTorus)) :
    Nonempty (FramedMeridian e) := by

 have z : IsClosed outerShell := isClosed_le continuous_const continuous_fst.norm
 have aux {x} : x ∉ outerShell→ x ∈ innerCylinder := fun a => closed_inner_subset (subset_closure a)
 refine ⟨outerShell.piecewise (e ∘ collarCoord) (p.capMap ∘ doubleRadius), ?_, ?_, ?_, ?_⟩
 · exact ContinuousOn.piecewise (fun _ t => (p.cap_matches_collar ⟨t.1, z.frontier_subset t.2⟩
       (le_antisymm (closed_inner_subset ((frontier_compl outerShell).symm ▸ t.2).1) (z.frontier_subset t.2))).symm)
     ((c.comp continuousOn_collarCoord collarCoord_mapsTo).mono (inter_subset_inter_right _ (closure_minimal Subset.rfl z)))
     ((p.cont.comp (by unfold doubleRadius;fun_prop) doubleRadius_mapsTo).mono (inter_subset_inter_right _ closed_inner_subset))
 · intro x a y b m
   unfold Set.piecewise at m
   split_ifs at m with u v v
   · exact (i.comp injOn_collarCoord collarCoord_mapsTo) ⟨a, u⟩ ⟨b, v⟩ m
   · exact (p.inj_across_seam ⟨b, aux v⟩ ⟨a, u⟩ m.symm).symm
   · exact p.inj_across_seam ⟨a, aux u⟩ ⟨b, v⟩ m
   exact injective_doubleRadius (p.inj (doubleRadius_mapsTo ⟨a, aux u⟩)
       (doubleRadius_mapsTo ⟨b, aux v⟩) m)
 · intro x a;unfold Set.piecewise;split_ifs with u
   · exact k (collarCoord_mapsTo ⟨a, u⟩)
   exact p.mapsTo (doubleRadius_mapsTo ⟨a, aux u⟩)

 intro r s a u y
 have rp:0<r:=by linarith [a.1]
 have l:‖r•circleVec y‖=r:=by rw[norm_smul_of_nonneg rp.le,norm_circleVec,mul_one]
 rw [Set.piecewise, ite_eq_left (show (r•circleVec y, s) ∈ outerShell from a.1.trans_eq l.symm),
       comp_apply, collarCoord, radialDirection]
 dsimp only
 split_ifs with n
 · exact ((norm_pos_iff.mp (l.symm ▸ rp)) n).elim
 rw [Topology.Cell.RadialHomeomorphism.dir_smul n (squareSphereHomeo y) _ rp.le rfl,
     squareSphereHomeo.symm_apply_apply, l]

end MeridianCap

end

end OAI.Geometry.DiskEmbedding

namespace OAI.Geometry.DiskEmbedding.ModelTorus

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication
open DifferentialTopology.Surgery (TorusAxis)

lemma mem_edges_iff {x : Topology.Cell.Plane} : x ∈ edges.carrier ↔ ‖x‖ = 1 := by
  rw[edges_eq_boundary];exact mem_sphere_zero_iff_norm

lemma vec_mem_edges (x) : circleVec x ∈ edges.carrier := mem_edges_iff.mpr (norm_circleVec x)

lemma exists_squareCircle {x : Topology.Cell.Plane} (m : x ∈ edges.carrier) :
    ∃y : Topology.Cell.SquareCircle, circleVec y = x :=
  ⟨squareSphereHomeo.symm ⟨x, mem_sphere_zero_iff_norm.mpr (mem_edges_iff.mp m)⟩, rfl⟩

def toCoords : TorusChart→TwoPlanes := Prod.map id circleVec

@[fun_prop] lemma continuous_toCoords : Continuous toCoords :=
  continuous_id.prodMap continuous_circleVec

lemma injective_toCoords : Injective toCoords := injective_id.prodMap circleVec_injective

lemma image_solid : toCoords '' Replication.solidTorus = ModelTorus.solidTorus.carrier := by
 unfold toCoords;rw[Replication.solidTorus, prodMap_image_prod, image_id, ModelTorus.solidTorus, EncodedProduct.carrier_prod, square_eq_box]
 simp_rw [show circleVec '' univ=edges.carrier from Set.ext fun _=>⟨by rintro ⟨x,_,rfl⟩;exact vec_mem_edges x,
    fun a=>by obtain ⟨y,rfl⟩:=exists_squareCircle a;exact ⟨y,trivial,rfl⟩⟩]

lemma mapsTo_solid : MapsTo toCoords Replication.solidTorus ModelTorus.solidTorus.carrier :=
  mapsTo_iff_image_subset.mpr image_solid.le

lemma image_interior :
    toCoords '' interior Replication.solidTorus =
      ModelTorus.solidTorus.carrier\ModelTorus.boundaryTorus.carrier := by
 rw[← image_solid]
 apply Subset.antisymm
 · rintro _ ⟨x, h, rfl⟩
   refine ⟨⟨_, interior_subset h, rfl⟩, fun b => ?_⟩
   have p : x ∈ Replication.boundaryTorus := (mem_boundaryTorus x).mpr (mem_edges_iff.mp b.1)
   rw [←diff_interior] at p;exact p.2 h
 rintro _ ⟨⟨x, h, rfl⟩, b⟩
 refine ⟨_, ?_, rfl⟩
 by_contra n
 exact b ⟨mem_edges_iff.mpr ((mem_boundaryTorus x).mp (diff_interior ▸ ⟨h, n⟩)), vec_mem_edges _⟩

abbrev innerSlot : TorusAxis→TwoPlanes→ThreePlanes
  | .first=>lowerSlot
  | .second=>upperSlot

def marking : MarkedBoundary TorusAxis ThreePlanes where
   carrier := complement.carrier
   outer x y := outerSlot (circleVec x, circleVec y)
   inner i x y := innerSlot i (circleVec x, circleVec y)

private lemma mapsTo_filledComplement(r) :
    MapsTo (innerSlot r) ModelTorus.solidTorus.carrier filledComplement.carrier :=
  mapsTo_iff_image_subset.mpr
  (by cases r; exact lowerSlot_subset;exact upperSlot_subset)

private lemma injective_innerSlot(r) : Injective (innerSlot r) := by
  cases r;exact injective_lowerSlot;exact injective_upperSlot

private lemma continuous_innerSlot(r) : Continuous (innerSlot r) := by
  cases r; exact continuous_lowerSlot;exact continuous_upperSlot

variable (h : MarkedSolidModel)

private def modelGraph : Topology.CompactGraph filledComplement.carrier Replication.solidTorus := h.graph.trans
   (Topology.CompactGraph.ofContinuousOn compact_solidTorus toCoords
       continuous_toCoords.continuousOn image_solid injective_toCoords.injOn).symm

private lemma modelGraph_rel {x y} :
    (modelGraph h).rel x y ↔ y ∈ Replication.solidTorus ∧ h.graph.rel x (toCoords y) := by
  constructor
  · rintro ⟨_, d, t, e, rfl, rfl⟩;exact ⟨e, d⟩
  exact fun ⟨a, t⟩ => ⟨_, t, _, a, rfl, rfl⟩

private lemma mem_interior {K} (u : Disjoint K (outerSlot '' ModelTorus.boundaryTorus.carrier))
    {x : ThreePlanes} {y : TorusChart}
   (a : x ∈ K)(v : (modelGraph h).rel x y) : y ∈ interior Replication.solidTorus := by
 by_contra n
 have d :=
   diff_interior ▸ (show y ∈ Replication.solidTorus \ interior
       Replication.solidTorus from ⟨(modelGraph h).mem_ran v, n⟩)
 have e : toCoords y ∈ ModelTorus.boundaryTorus.carrier :=
   ⟨mem_edges_iff.mpr ((mem_boundaryTorus y).mp d), vec_mem_edges _⟩
 exact disjoint_left.mp u a ⟨_, e, h.graph.left_unique (h.boundary_marking _ e)
     (((modelGraph_rel h).mp v).2)⟩

private def innerTori : TorusFamily TorusAxis where
   e r := (modelGraph h).ambientFun ∘ innerSlot r ∘ toCoords
   mapsTo r x u := mem_interior h (K := innerSlot r '' ModelTorus.solidTorus.carrier) (by cases r;exact outer_disjoint_lower.symm;exact outer_disjoint_upper.symm)
      ⟨_, mapsTo_solid u, rfl⟩ ((modelGraph h).rel_ambientFun (mapsTo_filledComplement r (mapsTo_solid u)))
   cont r := (modelGraph h).continuousOn.comp ((continuous_innerSlot r).comp continuous_toCoords).continuousOn ((mapsTo_filledComplement _).comp mapsTo_solid)
   inj r := (modelGraph h).injOn.comp ((injective_innerSlot _).comp injective_toCoords).injOn ((mapsTo_filledComplement _).comp mapsTo_solid)

   disjoint := by
     intro r t n; rw[onFun, disjoint_left]
     rintro _ ⟨x, u, rfl⟩ ⟨y, v, e⟩
     have f : innerSlot r (toCoords x) = innerSlot t (toCoords y) :=
       (modelGraph h).injOn (mapsTo_filledComplement _ (mapsTo_solid u))
        (mapsTo_filledComplement _ (mapsTo_solid v)) e.symm
     have p :
         Disjoint (innerSlot r '' ModelTorus.solidTorus.carrier)
           (innerSlot t '' ModelTorus.solidTorus.carrier) := by
       cases r <;> cases t <;> first | exact disjoint_inner_slots | exact disjoint_inner_slots.symm | exact (n rfl).elim
     exact disjoint_left.mp p ⟨_, mapsTo_solid u, rfl⟩ ⟨_, mapsTo_solid v, f.symm⟩

private lemma inner_marking (r) {x : TorusChart} (u : x ∈ Replication.solidTorus) :
   (modelGraph h).rel (innerSlot r (toCoords x)) ((innerTori h).e r x) :=
     (modelGraph h).rel_ambientFun (mapsTo_filledComplement _ (mapsTo_solid u))

private lemma outer_marking {x : TorusChart} (m : x ∈ Replication.boundaryTorus) :
   (modelGraph h).rel (outerSlot (toCoords x)) x := (modelGraph_rel h).mpr ⟨boundaryTorus_subset m,
     h.boundary_marking _ ⟨mem_edges_iff.mpr ((mem_boundaryTorus x).mp m), vec_mem_edges _⟩⟩

private lemma matches_inner (r) :
    (modelGraph h).Matches (innerSlot r ''
        (ModelTorus.solidTorus.carrier\ModelTorus.boundaryTorus.carrier))
      (openSolidImage ((innerTori h).e r)) := by
 rw [← image_interior, ← image_comp]
 intro z t p
 constructor
 · rintro ⟨x, u, rfl⟩
   exact ⟨_, u, (modelGraph h).right_unique (inner_marking h r (interior_subset u)) p⟩
 rintro ⟨x, u, rfl⟩
 exact ⟨_, u, (modelGraph h).left_unique (inner_marking h r (interior_subset u)) p⟩

private lemma matches_complement :
    (modelGraph h).Matches complement.carrier (innerTori h).complement := by
 rw [complement_eq, TorusFamily.complement]
 have a: (⋃i,openSolidImage ((innerTori h).e i))=openSolidImage ((innerTori h).e .first) ∪ openSolidImage ((innerTori h).e .second):=by
     ext; rw[mem_iUnion]
     exact ⟨by rintro ⟨r,x⟩;cases r;exact Or.inl x;exact Or.inr x,
           fun d => d.elim (fun b => ⟨_, b⟩) (fun b => ⟨_, b⟩)⟩
 rw [a, sdiff_eq, sdiff_eq]
 exact (modelGraph h).matches_inter (modelGraph h).matches_all
  ((modelGraph h).matches_compl ((modelGraph h).matches_union (matches_inner h .first) (matches_inner h .second)))

private lemma realizesMarking : RealizesMarking marking (innerTori h) := by
 refine ⟨(modelGraph h).symm.restrict sdiff_subset (by change complement.carrier ⊆ _; rw[complement_eq];exact sdiff_subset)
   ((modelGraph h).matches_symm (matches_complement h)) (innerTori h).compact_complement.isClosed, ?_, ?_⟩
 · intro x y
   have a := (mem_boundaryTorus (circleVec x, y)).mpr (norm_circleVec _)
   exact ⟨outer_marking h a, (innerTori h).boundary_subset_complement a⟩
 intro r x y
 have a := (mem_boundaryTorus (circleVec x, y)).mpr (norm_circleVec _)
 exact ⟨inner_marking h r (boundaryTorus_subset a), (innerTori h).maps_boundary r a⟩

private lemma projectsToSides : (innerTori h).ProjectsToSides := by
 intro i;cases i

 · left; intro x b
   have t:= h.preserves_horizontal (((modelGraph_rel h).mp (inner_marking h .first b)).2)
   exact ⟨t.1, fun a => congr_arg Prod.snd (t.2 a)⟩
 right;intro x a
 have t := h.preserves_horizontal (((modelGraph_rel h).mp (inner_marking h .second a)).2)
 exact ⟨t.1, fun a => congr_arg Prod.snd (t.2 ((abs_neg (horiz x.2)).symm ▸ a :
       |-horiz x.2|≠1))⟩

private lemma cylinder_eq_box : Topology.Cell.unitBox Topology.Cell.Space3 = cylinder.carrier := by
 ext x
 rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le, cylinder,
     EncodedProduct.carrier_prod, square_eq_box,
    mem_prod, mem_closedBall_zero_iff]
 rfl

private lemma meridianCap (r) (p : MeridianFamily (innerSlot r)) :
    Nonempty (MeridianCap ((innerTori h).e r)) := by
 have rw := cylinder_eq_box.symm ▸ p.mapsTo
 refine ⟨(modelGraph h).ambientFun ∘ p.chart, ?_, (modelGraph h).continuousOn.comp
     (cylinder_eq_box.symm ▸ p.cont) rw,
   (modelGraph h).injOn.comp (cylinder_eq_box.symm ▸ p.inj) rw, ?_, ?_⟩
 · intro x a
   refine mem_interior h p.avoids_outer ?_ ((modelGraph h).rel_ambientFun (rw a))
   exact ⟨_, cylinder_eq_box ▸ a, rfl⟩
 · intro s y u;rw[comp_apply, p.boundary_marking _ s (abs_le.mp u) (vec_mem_edges _)];rfl

 intro x w b u a
 have t : p.chart x = innerSlot r (toCoords w) :=
   (modelGraph h).injOn (rw b) (mapsTo_filledComplement r (mapsTo_solid u)) a
 obtain ⟨y, v, e⟩ := p.inter_subset (show innerSlot r (toCoords w) ∈ _ from
    ⟨⟨_, cylinder_eq_box ▸ b, t⟩, ⟨_, mapsTo_solid u, rfl⟩⟩)
 exact ((congrArg (fun z : TwoPlanes => z.1.1) (injective_innerSlot r e)).symm).trans
   (show y.1.1 = -1 from v.1.1)

theorem exists_marked_tori :
    ∃C, RealizesMarking marking C ∧ C.ProjectsToSides ∧ ∀i, Nonempty (FramedMeridian (C.e i)) := by
 obtain ⟨h⟩ := exists_markedSolidModel
 refine ⟨innerTori h, realizesMarking h, projectsToSides h, ?_⟩
 intro i
 obtain ⟨p⟩:Nonempty (MeridianFamily (innerSlot i)):=by cases i; exact lower_meridian;exact upper_meridian
 exact (meridianCap h i p).some.exists_framedMeridian ((innerTori h).cont _) ((innerTori h).inj _)
   ((innerTori h).mapsTo _)

end

end OAI.Geometry.DiskEmbedding.ModelTorus
