module

public import OAI.GeometricTopology.MeridianCollar.Extension

namespace OAI

@[expose] public section

/-!
The inclusion of the square boundary identifies the solid torus and its faces with their
cubical models.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology.ModelTori
open TorusSubdivision
open DifferentialTopology.Handles (TorusFactor)

-- the clocks alone.
lemma norm_sq {x : Plane} :
    x ∈ squareBoundary.s ↔ ‖x‖= 1 := by rw[Sq_sphere]; exact mem_sphere_zero_iff_norm
lemma circlePoint_mem_squareBoundary (x) : circlePoint x ∈ squareBoundary.s :=
    norm_sq.mpr (norm_ring x)
lemma rings_surj {x : Plane} (m : x ∈ squareBoundary.s) : ∃ y : SquareBoundary, circlePoint y = x :=
  ⟨boundaryEquivSphere.symm ⟨x, mem_sphere_zero_iff_norm.mpr (norm_sq.mp m)⟩, rfl⟩

/-- Move across boundary abstraction. -/
def includeBoundary : OpenSolidTorus → planePair := Prod.map id circlePoint
@[fun_prop] lemma cont_includeBoundary : Continuous includeBoundary := continuous_id.prodMap continuous_circlePoint
lemma includeBoundary_inj : Injective includeBoundary := injective_id.prodMap injective_circlePoint
lemma includeBoundary_image : includeBoundary '' solid = solidTorus.s := by
 unfold includeBoundary; rw[solid, prodMap_image_prod, image_id, solidTorus, Tiny.prod_s, Pq_ball]
 simp_rw [show circlePoint '' univ = squareBoundary.s from Set.ext fun _ => ⟨by rintro ⟨x, _, rfl⟩; exact circlePoint_mem_squareBoundary x,
    fun a => by obtain ⟨y, rfl⟩ := rings_surj a; exact ⟨y, trivial, rfl⟩⟩]

lemma includeBoundary_maps : MapsTo includeBoundary solid solidTorus.s :=
    mapsTo_iff_image_subset.mpr includeBoundary_image.le
lemma includeBoundary_inside : includeBoundary '' interior solid = solidTorus.s\torusBoundary.s := by
 rw[← includeBoundary_image]
 apply Subset.antisymm
 · rintro _ ⟨x, h, rfl⟩
   refine ⟨⟨_, interior_subset h, rfl⟩, fun b =>?_⟩
   have p : x ∈ boundaryTorus := (mem_boundaryTorus x).mpr (norm_sq.mp b.1)
   rw [←boundaryTorus_ring] at p; exact p.2 h
 rintro _ ⟨⟨x, h, rfl⟩, b⟩
 refine ⟨_, ?_, rfl⟩
 by_contra n
 exact b ⟨norm_sq.mpr ((mem_boundaryTorus x).mp (boundaryTorus_ring ▸ ⟨h, n⟩)), circlePoint_mem_squareBoundary _⟩

abbrev childEmbedding : TorusFactor → planePair → planeTriple
  | .first => firstEmbedding
  | .second => secondEmbedding

def modelAttachments : AttachingMaps TorusFactor planeTriple where
   boundarySet := Outside.s
   outerMap x y := outerEmbedding (circlePoint x, circlePoint y)
   innerMaps i x y := childEmbedding i (circlePoint x, circlePoint y)
lemma maps_child_into_model (r) : MapsTo (childEmbedding r) solidTorus.s filledComplement.s :=
    mapsTo_iff_image_subset.mpr
  (by cases r; exact firstTube_subset; exact secondTube_subset)
lemma injective_childEmbedding (r) : Injective
    (childEmbedding r) := by cases r; exact injective_firstEmbedding; exact injective_secondEmbedding
lemma continuous_childEmbedding (r) : Continuous
    (childEmbedding r) := by cases r; exact continuous_firstEmbedding; exact continuous_secondEmbedding

variable (h : RelativeIdentification)

def relativeGraph : CompactGraph filledComplement.s solid := h.graph.trans
   (CompactGraph.ofInjection solid_compact includeBoundary cont_includeBoundary.continuousOn includeBoundary_image includeBoundary_inj.injOn).symm

lemma relativeGraph_eq {x y} : (relativeGraph h).rel x y ↔ y ∈ solid ∧ h.graph.rel x
    (includeBoundary y) := by
  constructor
  · rintro ⟨_, d, t, e, rfl, rfl⟩; exact ⟨e, d⟩
  exact fun ⟨a, t⟩ => ⟨_, t, _, a, rfl, rfl⟩

lemma mem_interior_solid {K} (u : Disjoint K (outerEmbedding '' torusBoundary.s))
    {x : planeTriple} {y : OpenSolidTorus}
   (a : x ∈ K) (v : (relativeGraph h).rel x y) : y ∈ interior solid := by
 by_contra n
 have d := boundaryTorus_ring ▸ (show y ∈ solid \ interior solid from ⟨(relativeGraph h).mem_target v, n⟩)
 have e : includeBoundary y ∈ torusBoundary.s := ⟨norm_sq.mpr ((mem_boundaryTorus y).mp d), circlePoint_mem_squareBoundary _⟩
 exact disjoint_left.mp u a ⟨_, e, h.graph.unique_left (h.boundary_fixed _ e) (((relativeGraph_eq h).mp v).2)⟩

def modelReplacement : TorusReplacement TorusFactor where
   e r := (relativeGraph h).extension ∘ childEmbedding r ∘ includeBoundary
   mapsTo_interior r x u := mem_interior_solid h (K := childEmbedding r '' solidTorus.s) (by cases r; exact disjoint_outer_first.symm; exact disjoint_outer_second.symm)
      ⟨_, includeBoundary_maps u, rfl⟩ ((relativeGraph h).graph_extension (maps_child_into_model r (includeBoundary_maps u)))
   cont r := (relativeGraph h).run_cont.comp ((continuous_childEmbedding r).comp cont_includeBoundary).continuousOn ((maps_child_into_model _).comp includeBoundary_maps)
   inj r := (relativeGraph h).run_inj.comp ((injective_childEmbedding _).comp includeBoundary_inj).injOn ((maps_child_into_model _).comp includeBoundary_maps)

   disjoint_images := by
     intro r t n; rw[onFun, disjoint_left]
     rintro _ ⟨x, u, rfl⟩ ⟨y, v, e⟩
     have f : childEmbedding r (includeBoundary x) = childEmbedding t (includeBoundary y) := (relativeGraph h).run_inj (maps_child_into_model _ (includeBoundary_maps u))
        (maps_child_into_model _ (includeBoundary_maps v)) e.symm
     have p : Disjoint (childEmbedding r '' solidTorus.s) (childEmbedding t '' solidTorus.s) := by
       cases r <;> cases t <;> first | exact disjoint_tubes | exact disjoint_tubes.symm | exact (n rfl).elim
     exact disjoint_left.mp p ⟨_, includeBoundary_maps u, rfl⟩ ⟨_, includeBoundary_maps v, f.symm⟩

lemma e_send (r) {x : OpenSolidTorus} (u : x ∈ solid) :
   (relativeGraph h).rel (childEmbedding r (includeBoundary x)) ((modelReplacement h).e r x) := (relativeGraph h).graph_extension (maps_child_into_model _ (includeBoundary_maps u))

lemma fixes_outer_boundary {x : OpenSolidTorus} (m : x ∈ boundaryTorus) :
   (relativeGraph h).rel (outerEmbedding (includeBoundary x)) x := (relativeGraph_eq h).mpr ⟨boundaryTorus_sub m,
     h.boundary_fixed _ ⟨norm_sq.mpr ((mem_boundaryTorus x).mp m), circlePoint_mem_squareBoundary _⟩⟩

lemma matches_child_interior (r) : (relativeGraph h).Matches
    (childEmbedding r '' (solidTorus.s\torusBoundary.s)) (interiorImage ((modelReplacement h).e r)) := by
 rw [← includeBoundary_inside,← image_comp]
 intro z t p
 constructor
 · rintro ⟨x, u, rfl⟩
   exact ⟨_, u, (relativeGraph h).unique_right (e_send h r (interior_subset u)) p⟩
 rintro ⟨x, u, rfl⟩
 exact ⟨_, u, (relativeGraph h).unique_left (e_send h r (interior_subset u)) p⟩

lemma matches_exterior : (relativeGraph h).Matches Outside.s (modelReplacement h).drilledTorus := by
 rw [outside_eq, TorusReplacement.drilledTorus]
 have a : (⋃i, interiorImage ((modelReplacement h).e i)) = interiorImage ((modelReplacement h).e .first) ∪ interiorImage ((modelReplacement h).e .second) := by
     ext; rw[mem_iUnion]
     exact ⟨by rintro ⟨r, x⟩; cases r; exact Or.inl x; exact Or.inr x,
           fun d => d.elim (fun b => ⟨_, b⟩) (fun b => ⟨_, b⟩)⟩
 rw [a, sdiff_eq, sdiff_eq]
 exact (relativeGraph h).matchesInter (relativeGraph h).matches_all
  ((relativeGraph h).matchesComplement ((relativeGraph h).matchesUnion (matches_child_interior h .first) (matches_child_interior h .second)))

lemma exact_modelAttachments : ExactReplacement modelAttachments (modelReplacement h) := by
 refine ⟨(relativeGraph h).symm.restrict sdiff_subset (by change Outside.s ⊆ _; rw[outside_eq]; exact sdiff_subset)
   ((relativeGraph h).matchesSymm (matches_exterior h)) (modelReplacement h).drilledTorus_compact.isClosed, ?_,?_⟩
 · intro x y
   have a := (mem_boundaryTorus (circlePoint x, y)).mpr (norm_ring _)
   exact ⟨fixes_outer_boundary h a, (modelReplacement h).boundary_subset_drilledTorus a⟩
 intro r x y
 have a := (mem_boundaryTorus (circlePoint x, y)).mpr (norm_ring _)
 exact ⟨e_send h r (boundaryTorus_sub a), (modelReplacement h).mapsTo_drilledTorus r a⟩

lemma replacement_compatible : (modelReplacement h).HasEdgeAngles := by
 intro i; cases i

 · left; intro x b
   have t := h.preserves_angle (((relativeGraph_eq h).mp (e_send h .first b)).2)
   exact ⟨t.1, fun a => congr_arg Prod.snd (t.2 a)⟩
 right; intro x a
 have t := h.preserves_angle (((relativeGraph_eq h).mp (e_send h .second a)).2)
 exact ⟨t.1, fun a => congr_arg Prod.snd (t.2 ((abs_neg (horizontalCoord x.2)).symm ▸ a :
       |-horizontalCoord x.2| ≠ 1))⟩

lemma barrel_eq : closedUnitBall ProductThreeSpace = squareCylinder.s := by
 ext x
 rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le, squareCylinder, Tiny.prod_s, Pq_ball,
    mem_prod, mem_closedBall_zero_iff]
 rfl

lemma exists_child_extension (r) (p : MeridianEmbedding (childEmbedding r)) : Nonempty
    (MeridianCollar ((modelReplacement h).e r)) := by
 have rw := barrel_eq.symm ▸ p.covers
 refine ⟨(relativeGraph h).extension ∘ p.map, ?_, (relativeGraph h).run_cont.comp (barrel_eq.symm ▸ p.cont) rw,
   (relativeGraph h).run_inj.comp (barrel_eq.symm ▸ p.inj) rw, ?_,?_⟩
 · intro x a
   refine mem_interior_solid h p.avoids ?_ ((relativeGraph h).graph_extension (rw a))
   exact ⟨_, barrel_eq ▸ a, rfl⟩
 · intro s y u; rw[comp_apply, p.mark _ s (abs_le.mp u) (circlePoint_mem_squareBoundary _)]; rfl

 intro x w b u a
 have t : p.map x = childEmbedding r (includeBoundary w) := (relativeGraph h).run_inj (rw b) (maps_child_into_model r (includeBoundary_maps u)) a
 obtain ⟨y, v, e⟩ := p.touches (show childEmbedding r (includeBoundary w) ∈ _ from
    ⟨⟨_, barrel_eq ▸ b, t⟩, ⟨_, includeBoundary_maps u, rfl⟩⟩)
 exact ((congrArg (fun z : planePair => z.1.1) (injective_childEmbedding r e)).symm).trans (show y.1.1 = -1 from v.1.1)

theorem exists_model_replacement :
    ∃ C, ExactReplacement modelAttachments C ∧ C.HasEdgeAngles ∧ ∀ i, Nonempty
    (CoreParametrization (C.e i)) := by
 obtain ⟨h⟩ := cube_lock
 refine ⟨modelReplacement h, exact_modelAttachments h, replacement_compatible h,?_⟩
 intro i
 obtain ⟨p⟩ : Nonempty (MeridianEmbedding (childEmbedding i)) := by cases i; exact exists_meridian_firstEmbedding; exact exists_meridian_secondEmbedding
 exact (exists_child_extension h i p).some.exists_coreParametrization ((modelReplacement h).cont _) ((modelReplacement h).inj _) ((modelReplacement h).mapsTo_interior _)

end GeometricTopology.ModelTori

end

end

end OAI
