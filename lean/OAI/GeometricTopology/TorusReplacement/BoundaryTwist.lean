module

public import OAI.GeometricTopology.TorusReplacement.Markings

namespace OAI

@[expose] public section

/-!
Extending a twist of the boundary coordinates across the exterior of a parametrized solid
torus.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology
open TorusSubdivision SquareCircle
open scoped CircleHomeomorphism

variable {ι : Type} [Finite ι]

namespace TorusReplacement
variable (C : TorusReplacement ι) (i : ι)

def singleComplement := solid \ interiorImage (C.e i)

omit [Finite ι] in
lemma isCompact_singleComplement : IsCompact (C.singleComplement i) := solid_compact.inter_right
    ((C.interior_solidImage i) ▸ isOpen_interior.isClosed_compl)
omit [Finite ι] in
lemma drilledTorus_outer : C.drilledTorus ⊆ C.singleComplement i :=
    sdiff_subset_sdiff_right (subset_iUnion (fun j => interiorImage (C.e j)) i)
omit [Finite ι] in
lemma mapsTo_singleComplement {j} (n : j ≠ i) : MapsTo (C.e j) solid (C.singleComplement i) := by
 intro x u; refine ⟨interior_subset (C.mapsTo_interior j u),?_⟩
 rintro ⟨y, d, r⟩
 exact n (C.index_eq_of_common_point j u ⟨y, interior_subset d, r⟩)
omit [Finite ι] in
lemma mem_singleComplement_iff {x : OpenSolidTorus} (u : x ∈ solid) :
    C.e i x ∈ C.singleComplement i ↔ x ∈ boundaryTorus := by
 constructor
 · intro h; rw[←boundaryTorus_ring]; exact ⟨u, fun t => h.2 ⟨_, t, rfl⟩⟩
 intro h; exact C.drilledTorus_outer i (C.mapsTo_drilledTorus i h)

end TorusReplacement

namespace CoreParametrization
variable {C : TorusReplacement ι} {i : ι} (h : CoreParametrization (C.e i))

def innerCylinder : Set ProductThreeSpace := closedBall 0 (1/2) ×ˢ closedBall 0 1
lemma isCompact_innerCylinder : IsCompact innerCylinder :=
    (isCompact_closedBall ..).prod (isCompact_closedBall ..)

lemma mem_innerCylinder (x) :
    x ∈ innerCylinder ↔ ‖x.1‖ ≤ 1/2 ∧ |x.2| ≤ 1 := by simp [innerCylinder, Real.norm_eq_abs]
lemma innerCylinder_subset : innerCylinder ⊆ closedUnitBall ProductThreeSpace := fun _ u => mem_closedBall_zero_iff.mpr
  (max_le (le_trans ((mem_innerCylinder _).mp u).1 (by norm_num)) ((mem_innerCylinder _).mp u).2)

def innerTube := h.tube '' innerCylinder
def tubeComplement := C.singleComplement i \ h.tube '' ball 0 1

omit [Finite ι] in
lemma isCompact_tubeComplement : IsCompact h.tubeComplement :=
    (C.isCompact_singleComplement i).inter_right
 (isOpen_image_of_injOn (euclideanAt_normedSpace (by simp [ProductThreeSpace, Plane, finrank_prod])) euclideanAt_openSolidTorus h.cont h.inj ball_subset_closedBall isOpen_ball).isClosed_compl

def tubeRadius (s : ℝ) := (s+3)/4
omit [Finite ι] in
lemma exists_tube_coordinates (t : Plane) (y : SquareBoundary) (u :‖t‖ ≤ 1) :
    let z : ProductThreeSpace := (tubeRadius t.1 • circlePoint y, t.2)
    tubeRadius t.1 ∈ Icc ((1 : ℝ)/2) 1 ∧ ‖z.1‖= tubeRadius t.1 ∧ z ∈ closedUnitBall ProductThreeSpace ∧
      h.tube z = C.e i (t, y) := by
  intro z
  have d :|t.1| ≤ 1 ∧ |t.2| ≤ 1 := max_le_iff.mp u
  have a : tubeRadius t.1 ∈ Icc ((1 : ℝ)/2) 1 := by
    rcases abs_le.mp d.1 with ⟨l, r⟩; unfold tubeRadius; constructor<;>linarith
  have m : ‖z.1‖= tubeRadius t.1 := by
    dsimp only [z]; rw [norm_smul_of_nonneg (by linarith[a.1]), norm_ring, mul_one]
  refine ⟨a, m, mem_closedBall_zero_iff.mpr (max_le (m.trans_le a.2) d.2),?_⟩
  exact (h.agrees_on_annulus a d.2 y).trans (congrArg _ (Prod.ext
    (Prod.ext (by dsimp only [rescaleRectangle, tubeRadius]; ring) rfl) rfl))

omit [Finite ι] in
lemma on_leftEdge_of_mem_innerTube {t : Plane} {y : SquareBoundary} (d :‖t‖ ≤ 1)
    (m : C.e i (t, y) ∈ h.innerTube) : t.1 = -1 := by
 obtain ⟨_, p, q⟩ := m
 obtain ⟨w, v, b, g⟩ := h.exists_tube_coordinates t y d
 obtain rfl := h.inj b (innerCylinder_subset p) (g.trans q.symm)
 have := v.symm.trans_le ((mem_innerCylinder _).mp p).1
 unfold tubeRadius at *; linarith [w.1]

omit [Finite ι] in
lemma innerTube_subset : h.innerTube ⊆ C.singleComplement i := by
 rintro a ⟨x, u, e⟩
 refine ⟨e ▸ interior_subset (h.mapsTo_interior (innerCylinder_subset u)),?_⟩
 rintro ⟨⟨t, y⟩, b, rfl⟩

 let d := (mem_solid _).mp (interior_subset b)
 have g := h.on_leftEdge_of_mem_innerTube d ⟨x, u, e⟩
 have l : (t, y) ∈ boundaryTorus := (mem_boundaryTorus _).mpr (d.antisymm (le_max_of_le_left (by simp [show t.1 = -1 from g])))
 rw [← boundaryTorus_ring] at l; exact l.2 b

omit [Finite ι] in
lemma innerTube_union_complement : h.innerTube ∪ h.tubeComplement = C.singleComplement i := by
 apply Subset.antisymm (union_subset h.innerTube_subset sdiff_subset)
 intro x d
 by_cases m : x ∈ h.tube '' ball 0 1
 swap; · exact Or.inr ⟨d, m⟩
 obtain ⟨⟨y, s⟩, v, rfl⟩ := m
 have e :‖y‖<1 ∧ |s|<1 := max_lt_iff.mp (mem_ball_zero_iff.mp v)
 refine Or.inl ⟨_, (mem_innerCylinder _).mpr ⟨?_, e.2.le⟩, rfl⟩
 dsimp; by_contra! k
 let a : SquareBoundary := boundaryEquivSphere.symm (RadialCoordinates.direction (show y ≠ 0 from norm_pos_iff.mp ((by norm_num : 0<(1 : ℝ)/2).trans k)))
 let t := rescaleRectangle ‖y‖ s
 have l :‖t‖<1 := max_lt (abs_lt.mpr (by dsimp only [t, rescaleRectangle]; constructor<;>linarith [e.1])) e.2
 have m : C.e i (t, a) = h.tube (y, s) := by
   calc
    _ = h.tube (‖y‖ • circlePoint a, s) := (h.agrees_on_annulus ⟨k.le, e.1.le⟩ e.2.le a).symm
    _ = h.tube (y, s) := (congrArg _ (Prod.ext (RadialCoordinates.show_dir (norm_pos_iff.mp ((by norm_num : 0<(1 : ℝ)/2).trans k))).symm rfl))
 exact l.ne ((mem_boundaryTorus _).mp ((C.mem_singleComplement_iff i ((mem_solid _).mpr l.le)).mp (m.symm ▸ d)))

/-- supported on interior of left edge -/
def SupportedOnLeftEdge (ξ : SquareBoundary → CircleHomeomorphism) : Prop :=
   ∀ u, ((circlePoint u).1 = -1 ∧ |(circlePoint u).2|<1 → False) → ξ u = Homeomorph.refl _

def leftEdgeFamily (ξ : SquareBoundary → CircleHomeomorphism) (s : ℝ) : CircleHomeomorphism :=
    ξ (squarePath (leftParameter s))
variable (ξ : SquareBoundary → CircleHomeomorphism)
def fiberRotation (c:Continuous ξ):ProductThreeSpace≃ₜ ProductThreeSpace where
    toFun t := (radialExtension (leftEdgeFamily ξ t.2) t.1, t.2)
    invFun t := ((radialExtension (leftEdgeFamily ξ t.2)).symm t.1, t.2)
    left_inv z := Prod.ext ((radialExtension _).symm_apply_apply z.1) rfl
    right_inv z := Prod.ext ((radialExtension _).apply_symm_apply z.1) rfl
    continuous_toFun := by unfold leftEdgeFamily leftParameter; fun_prop
    continuous_invFun := by simp_rw [radialExtension_symm]; unfold leftEdgeFamily leftParameter; fun_prop
variable (c : Continuous ξ)

lemma fiberRotation_mem_iff {x} : fiberRotation ξ c x ∈ innerCylinder ↔ x ∈ innerCylinder := by
 simp only [mem_innerCylinder]
 exact and_congr (iff_of_eq (by rw [show ‖(fiberRotation ξ c x).1‖=‖x.1‖ from norm_radialExtension ..])) Iff.rfl

lemma mapsTo_fiberRotation : MapsTo (fiberRotation ξ c) innerCylinder (closedUnitBall ProductThreeSpace) := fun _ u =>
 innerCylinder_subset ((fiberRotation_mem_iff ξ c).mpr u)

lemma image_fiberRotation : (fiberRotation ξ c) '' innerCylinder = innerCylinder := by
 apply (fiberRotation ξ c).surjective.preimage_injective
 rw[preimage_image_eq _ (fiberRotation ξ c).injective]
 exact Set.ext fun _ => (fiberRotation_mem_iff ξ c).symm

def rotationGraph : CompactGraph h.innerTube h.innerTube :=
    CompactGraph.ofImages isCompact_innerCylinder h.tube
    (h.tube ∘ fiberRotation ξ c)
    (h.cont.mono innerCylinder_subset)
    (h.cont.comp (fiberRotation ξ c).continuous.continuousOn (mapsTo_fiberRotation ξ c))
    rfl (by rw[image_comp, image_fiberRotation]; rfl)
    (fun _ d _ k => (h.inj.eq_iff (innerCylinder_subset d) (innerCylinder_subset k)).trans
     (fiberRotation ξ c).injective.eq_iff.symm |>.trans
      (h.inj.eq_iff (mapsTo_fiberRotation ξ c d) (mapsTo_fiberRotation ξ c k)).symm)

variable {ξ}

omit [Finite ι] in
lemma rotationGraph_fixed (ℓ : SupportedOnLeftEdge ξ) {x : OpenSolidTorus}
    (u : x ∈ h.tubeComplement) (d : x ∈ h.innerTube) :
   (h.rotationGraph ξ c).rel x x := by
 obtain ⟨v, a, rfl⟩ := d
 have w :|v.2| ≤ 1 := ((mem_innerCylinder _).mp a).2
 have b : leftEdgeFamily ξ v.2 = Homeomorph.refl _ := by
   apply ℓ
   rintro ⟨-, i⟩; rw[(squarePath_left (abs_le.mp w)).2] at i
   exact u.2 ⟨_, mem_ball_zero_iff.mpr
     (max_lt (((mem_innerCylinder _).mp a).1.trans_lt (by norm_num)) i), rfl⟩
 exact ⟨_, a, rfl, congrArg _ (show fiberRotation ξ c v = v from Prod.ext
     (show radialExtension _ _ = _ by rw[b, radialExtension_refl]) rfl)⟩

include h c in
omit [Finite ι] in
/-- Twist the exterior, agrees everywhere on A's brim,
fixes all the foot. Does move other tori as necessary. -/
theorem exists_boundary_twist (ℓ : SupportedOnLeftEdge ξ) :
   ∃ p : CompactGraph (C.singleComplement i) (C.singleComplement i),
     (∀ x ∈ boundaryTorus, p.rel x x) ∧ ∀ u v : SquareBoundary, p.rel (C.e i (circlePoint u, v)) (C.e i (circlePoint u, ξ u v)) := by
 let f := h.rotationGraph ξ c
 refine ⟨(f.glueUnion (CompactGraph.refl h.isCompact_tubeComplement) ?a).cast h.innerTube_union_complement h.innerTube_union_complement,?_,?_⟩
 case a =>
   intro x y z t b e; obtain ⟨m, rfl⟩ := CompactGraph.refl_iff.mp e
   constructor <;> rintro rfl
   · exact f.unique_right b (h.rotationGraph_fixed c ℓ m (f.mem_source b))
   exact f.unique_left b (h.rotationGraph_fixed c ℓ m (f.mem_target b))
 · intro x t
   have n : x ∈ C.singleComplement i := C.drilledTorus_outer i (C.boundary_subset_drilledTorus t)
   rcases h.innerTube_union_complement.symm.le n with a|a
   · rw[←boundaryTorus_ring] at t; obtain ⟨z, u, rfl⟩ := a
     exact (t.2 (h.mapsTo_interior (innerCylinder_subset u))).elim
   exact Or.inr (CompactGraph.refl_iff.mpr ⟨a, rfl⟩)
 intro u v
 by_cases e : (circlePoint u).1 = -1
 · refine Or.inl ?_
   let r := (circlePoint u).2
   have a : |r| ≤ 1 := le_trans (le_max_right _ _) (norm_ring u).le
   have eq : rescaleRectangle (1/2) r = circlePoint u := Prod.ext (e ▸ (by unfold rescaleRectangle; norm_num)) rfl
   have k (y) : h.tube ((1/2 : ℝ) • circlePoint y, r) = C.e i (circlePoint u, y) :=
       (h.agrees_on_annulus (by norm_num) a y).trans (congrArg _ (Prod.ext eq rfl))

   refine ⟨_, (mem_innerCylinder _).mpr ⟨(show ‖(1/2 : ℝ) • circlePoint v‖ ≤ _ by simp [norm_smul]), a⟩,
       k v,?_⟩

   change h.tube (radialExtension (leftEdgeFamily ξ r) _, r) = _
   rw [radialExtension_smul _ _ _ (by norm_num)]
   rw [leftEdgeFamily, injective_circlePoint ((squarePath_left (abs_le.mp a)).2.trans (show (-1, r) = circlePoint u from Prod.ext e.symm rfl))]
   exact k _
 rw[ℓ u (fun d => e d.1)]
 refine Or.inr (CompactGraph.refl_iff.mpr ⟨?_, rfl⟩)
 have n := C.drilledTorus_outer i (C.mapsTo_drilledTorus i ((mem_boundaryTorus (circlePoint u, v)).mpr (norm_ring _)))
 exact (h.innerTube_union_complement.symm.le n).resolve_left fun j => e (h.on_leftEdge_of_mem_innerTube (norm_ring u).le j)

end CoreParametrization

end GeometricTopology

end

end

end OAI
