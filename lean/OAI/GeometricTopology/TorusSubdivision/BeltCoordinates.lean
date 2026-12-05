module

public import OAI.GeometricTopology.NestedDecomposition.Approximation
public import OAI.GeometricTopology.Shrinking.GeneralPositionFamily

namespace OAI

@[expose] public section

/-!
Belt coordinates for the attaching regions of the handles, using the maximum norm on products.
-/
namespace GeometricTopology.TorusSubdivision
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking InvarianceOfDomain Point
open scoped InvarianceOfDomain.Point OnePoint

set_option autoImplicit false
noncomputable section

abbrev PlaneProduct := Plane × Plane
abbrev OpenSolidTorus := Plane × SquareBoundary
abbrev BandSpace := OpenSolidTorus × ℝ
abbrev CompactifiedSpace := OnePoint PlaneProduct

@[simp] theorem finrank_planeProduct : Module.finrank ℝ PlaneProduct = 4 := by simp [PlaneProduct, Plane]

/-- base radial bands. -/
abbrev circlePoint (x : SquareBoundary) := x.val.val
@[simp] theorem norm_ring (x : SquareBoundary) : ‖circlePoint x‖= 1 := x.prop

def boundaryEquivSphere : SquareBoundary ≃ₜ Metric.sphere (0:Plane) 1 where
  toFun x := ⟨circlePoint x, mem_sphere_zero_iff_norm.mpr x.prop⟩
  invFun x := ⟨⟨x.val, sphere_subset_closedBall x.prop⟩, mem_sphere_zero_iff_norm.mp x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop

theorem rank_plane_gt_one : 1 < Module.rank ℝ Plane := by
  rw [← Module.finrank_eq_rank]; norm_num [Plane]

scoped instance : PathConnectedSpace SquareBoundary := by
  let _ := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere rank_plane_gt_one (0 : Plane) zero_le_one)
  exact boundaryEquivSphere.symm.surjective.pathConnectedSpace boundaryEquivSphere.symm.continuous

def markedAngle : SquareBoundary :=
    boundaryEquivSphere.symm ⟨(1, 0), mem_sphere_zero_iff_norm.mpr (by simp)⟩

scoped instance : Inhabited SquareBoundary := ⟨markedAngle⟩

abbrev expPolar (v : SquareBoundary × ℝ) : Plane := Real.exp v.2 • circlePoint v.1

theorem cone_open : IsOpenEmbedding expPolar := spin_open.comp
 ((boundaryEquivSphere.prodCongr Real.expOrderIso.toHomeomorph).isOpenEmbedding)

@[simp] theorem norm_cone (v : SquareBoundary × ℝ) : ‖expPolar v‖ = Real.exp v.2 := by
  rw [expPolar, norm_smul_of_nonneg (Real.exp_pos _).le, norm_ring, mul_one]

@[simp] theorem cone_range : range expPolar = {0}ᶜ := by
  change range (polarHomeomorph Plane ∘ (boundaryEquivSphere.prodCongr Real.expOrderIso.toHomeomorph)) = _
  rw [range_comp]; simp [spin_range]

/-- OpenSolidTorus × log(height) coordinates -> point in the single sphere model. -/
abbrev bandEmbedding (x : BandSpace) : CompactifiedSpace := point (x.1.1, expPolar (x.1.2, x.2))
theorem isOpenEmbedding_bandEmbedding : IsOpenEmbedding bandEmbedding :=
  OnePoint.isOpenEmbedding_coe.comp ((IsOpenEmbedding.id.prodMap cone_open).comp
    (Homeomorph.prodAssoc Plane SquareBoundary ℝ).isOpenEmbedding)

def solid : Set OpenSolidTorus := closedUnitBall Plane ×ˢ univ

def boundaryTorus : Set OpenSolidTorus := unitSphereSet Plane ×ˢ univ

@[simp] theorem mem_solid (x : OpenSolidTorus) : x ∈ solid ↔ ‖x.1‖ ≤ 1 := (and_iff_left (mem_univ x.2)).trans mem_closedBall_zero_iff
@[simp] theorem mem_boundaryTorus (x : OpenSolidTorus) : x ∈ boundaryTorus ↔ ‖x.1‖= 1 := (and_iff_left (mem_univ x.2)).trans mem_sphere_zero_iff_norm

lemma solidInterior : (interior solid) = ball 0 1 ×ˢ (univ : Set SquareBoundary) := by
  rw [solid, interior_prod_eq, closedUnitBall, interior_closedBall _ one_ne_zero, interior_univ]

@[simp] lemma mem_interior_solid (x : OpenSolidTorus) : x ∈ interior solid ↔ ‖x.1‖<1 := solidInterior ▸ (and_iff_left (mem_univ x.2)).trans mem_ball_zero_iff
lemma boundaryTorus_sub : boundaryTorus ⊆ solid := prod_mono sphere_subset_closedBall Subset.rfl
lemma boundaryTorus_ring : solid \ interior solid = boundaryTorus := by
  ext x; rw [Set.mem_sdiff, mem_solid, mem_interior_solid, mem_boundaryTorus, not_lt]; exact le_antisymm_iff.symm

lemma solid_compact : IsCompact solid := (isCompact_closedBall ..).prod isCompact_univ
lemma boundaryTorus_compact : IsCompact boundaryTorus := (isCompact_sphere ..).prod isCompact_univ
lemma solid_con : IsConnected solid :=
    ( (convex_closedBall (0 : Plane) 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩).prod isConnected_univ
lemma boundaryTorus_con : IsConnected boundaryTorus :=
    (isPathConnected_sphere rank_plane_gt_one _ zero_le_one).isConnected.prod isConnected_univ

/-- Components of the drilled torus **complement**, belt part, stay connected in the model.
No link splitting assumptions. -/
theorem minus_open {X : Type*} [TopologicalSpace X] {A B : Set X} (h : IsPreconnected A) (v : B ⊆ A)
    (b : IsClosed B) (p : (frontier B).Nonempty) (k : IsPreconnected (frontier B)) : IsConnected (A \ interior B) := by
  let T := A \ interior B
  have m : frontier B ⊆ T := fun x h => ⟨v (b.frontier_subset h), h.2⟩
  refine ⟨p.mono m,?_⟩
  -- separate a relative union by extending across B on side including frontier
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro u w x y a d
  have i {u w : Set X} (x : IsOpen u) (y : IsOpen w) (a : T ⊆ u ∪ w) (d : T ∩ (u ∩ w) =∅)
      (e : frontier B ⊆ u) : T ⊆ u := by
    let W := w \ B
    let V := u ∪ interior B
    have P : A ⊆ V ∪ W := by
      intro z h; by_cases t : z ∈ interior B; exact Or.inl (Or.inr t)
      rcases a ⟨h, t⟩ with g|g; exact Or.inl (Or.inl g)
      by_cases v : z ∈ B; exact Or.inl (Or.inl (e ⟨subset_closure v, t⟩))
      exact Or.inr ⟨g, v⟩
    have u' : A ∩ (V ∩ W) = ∅ := eq_empty_iff_forall_notMem.mpr (by
      rintro z ⟨u, r|r, t, f⟩; exact notMem_empty z (d ▸ (show z ∈ T ∩ _ from ⟨⟨u, notMem_subset interior_subset f⟩, r, t⟩)); exact f (interior_subset r))
    rcases isPreconnected_iff_subset_of_disjoint.mp h V W (x.union isOpen_interior) (y.sdiff b) P u' with g|g
    · exact fun t z => (g z.1).resolve_right z.2
    obtain ⟨z, p⟩ := p; exact ( (g (sdiff_subset (m p))).2 (b.frontier_subset p)).elim
  rcases isPreconnected_iff_subset_of_disjoint.mp k u w x y (m.trans a) (subset_empty_iff.mp ((inter_subset_inter_left (u ∩ w) m).trans (subset_of_eq d))) with k|k
  · exact Or.inl (i x y a d k)
  exact Or.inr (i y x (union_comm u w ▸ a) (by rw [inter_comm w u]; exact d) k)

-- thickenings of knot regions for one band.
structure TorusChart where
  e : OpenSolidTorus → OpenSolidTorus
  embeds : IsOpenEmbedding e

namespace TorusChart

def id : TorusChart := ⟨_root_.id, IsOpenEmbedding.id⟩
def compose (c d : TorusChart) : TorusChart := ⟨c.e ∘ d.e, c.embeds.comp d.embeds⟩
variable (c : TorusChart)

abbrev solidImage := c.e '' solid
abbrev boundaryImage := c.e '' boundaryTorus
lemma solidImage_compact : IsCompact c.solidImage := solid_compact.image c.embeds.continuous
lemma boundaryImage_compact : IsCompact c.boundaryImage :=
    boundaryTorus_compact.image c.embeds.continuous

lemma boundary_subset : c.boundaryImage ⊆ c.solidImage := image_mono boundaryTorus_sub
lemma frontier_solidImage : frontier c.solidImage = c.boundaryImage := by
  unfold frontier solidImage; rw [c.solidImage_compact.isClosed.closure_eq, inside_map _ c.embeds,
    ← image_sdiff c.embeds.injective, boundaryTorus_ring]

lemma connected_drilled {ι : Type*} {c : ι → TorusChart}
    (h : Pairwise (Disjoint on TorusChart.solidImage ∘ c))
    (p : ∀ i, (c i).solidImage ⊆ solid) (I : Set ι) (b : I.Finite) :
    IsConnected (solid \ ⋃ i ∈ I, interior (c i).solidImage) := by
  induction I, b using Set.Finite.induction_on with
  | empty => simpa using solid_con
  | @insert i s m f k =>
    rw [biUnion_insert, union_comm,← sdiff_sdiff]
    have w : IsConnected (frontier (c i).solidImage) := by
      rw [(c i).frontier_solidImage]; exact boundaryTorus_con.image _
        (c i).embeds.continuous.continuousOn
    refine minus_open k.isPreconnected ?_ (c i).solidImage_compact.isClosed w.nonempty w.isPreconnected
    intro x a; refine ⟨p _ a, fun t => ?_⟩
    obtain ⟨j, t, f⟩ := mem_iUnion₂.mp t; exact disjoint_left.mp (h (show i ≠ j by rintro rfl; contradiction)) a (interior_subset f)
end TorusChart
end
end GeometricTopology.TorusSubdivision

end

end OAI
