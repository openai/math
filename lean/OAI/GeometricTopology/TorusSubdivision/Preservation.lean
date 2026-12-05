module

public import OAI.GeometricTopology.TorusSubdivision.AnnularCharts
public import Mathlib.Topology.Separation.Lemmas

namespace OAI

@[expose] public section
namespace GeometricTopology.TorusSubdivision
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking NestedDecomposition InvarianceOfDomain Point InitialBand
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint Shrinking.NullDecomposition
set_option autoImplicit false
noncomputable section

/-- make sure exterior of the *forward resource in the model four-sphere* will not affect the
projection argument for confining (the resource for the Whitney discs inside the actor manifold
is then fed by an embedding of the metered region). The horizontal extension is protected, the
`view` conditions here are all *finite* geometry/attachment information. -/
structure ProtectedRegion (H : AttachingRegion) (O : Set CompactifiedSpace) : Prop where
  landing : InitialAttachment H
  isOpen : IsOpen O
  view : ∀ y, y ∉ O →
     (∃ x, point x = y ∧ point x ∈ outerAnnulus ∧ 3/2<‖x.1‖) ∨
     ∃ C X, IsPreconnected C ∧ y ∈ C ∧ X ∈ C ∧ X ∈ outerAnnulus ∧ X ∈ exteriorSet ∧
        Disjoint C (interior H.carrier) ∧ C ∩ outerAnnulus ⊆ exteriorSet
namespace ProtectedRegion
variable {f : AttachingRegion → Prop} {H : AttachingRegion} {O : Set CompactifiedSpace}
  (c : f H) (p : ProtectedRegion H O) (d : RefinementSystem (p.landing.initialStage c))

local instance : SimplyConnectedSpace CompactifiedSpace := simple_sphere finrank_planeProduct
local instance {f : AttachingRegion → Prop} {s : SubdivisionStage f} (d : RefinementSystem s) : SimplyConnectedSpace (↥(d.ballLimitᶜ)) := d.nestedBalls.simplyConnected_compl
local instance {f : AttachingRegion → Prop} {s : SubdivisionStage f} (d : RefinementSystem s) : LocallyPathConnectedSpace ↥(d.ballLimitᶜ) := d.nestedBalls.isClosed_limit.isOpen_compl.locallyPathConnectedSpace

abbrev exteriorElement : d.collapseFamily :=
    ⟨exteriorSet, d.initial_subset (p.landing.exterior_mem c)⟩

-- show anywhere out there, only constant projection
theorem image_subsingleton {C : Set CompactifiedSpace} (v : IsPreconnected C)
    (b : C ∩ d.ambientLimit ⊆ outerAnnulus ∩ exteriorSet) :
    (d.approximationData.ambientQuotient '' C).Subsingleton := by
  refine d.approximationData.decomposition.projection_size.countable.isTotallyDisconnected _ ?_ (v.image _ d.approximationData.cont.continuousOn)
  rintro _ ⟨y, k, rfl⟩; by_cases e : y ∈ d.ambientLimit
  · have W := b ⟨k, e⟩; rw [← d.approximationData.quotients_agree (d.extends_initialIdentification.maps (p.landing.identity_on_annulus c y W.1))]
    exact (d.approximationData.singular_iff y).2 (mem_iUnion.mpr ⟨exteriorElement c p d, W.2⟩)
  exact d.approximationData.mem_singular e

/-! Control of the quotient away from the attaching region. -/
lemma identified_with_infinity {x} (h : x ∈ exteriorSet) (s : x ∈ outerAnnulus)
    {C : Set CompactifiedSpace} (l : IsPreconnected C) (k : Disjoint C (interior H.carrier))
    (b : C ∩ outerAnnulus ⊆ exteriorSet)
    (t : x ∈ C) {y} (u : y ∈ C) : d.approximationData.ambientQuotient y = d.approximationData.modelQuotient ∞ := by
  have i : C ∩ d.ambientLimit ⊆ outerAnnulus ∩ exteriorSet := by
    intro x v; have P : x ∈ outerAnnulus := by
      by_contra H
      exact disjoint_left.mp k v.1 ((p.landing.interior_initialRegion c) ▸ d.ambient_extension_subset ⟨v.2, H⟩)
    exact ⟨P, b ⟨v.1, P⟩⟩
  rw [(image_subsingleton c p d l i) (mem_image_of_mem _ u)
    (mem_image_of_mem _ t),
    ← d.approximationData.quotients_agree (d.extends_initialIdentification.maps (p.landing.identity_on_annulus c _ s))]
  exact (d.approximationData.index_pair (i := exteriorElement c p d) (x :=∞) far_free).2 h

/-- Position control using projection. Reachable from the inside slab. -/
theorem mem_protectedRegion {x y} (m : x ∈ Rect.closed (3/2) (1/2))
    (b : d.approximationData.Corresponds x y) :
    y ∈ O := by
  have e : y ∉ d.approximationData.ambientQuotient ⁻¹' {d.approximationData.modelQuotient ∞} := by
    intro k; have l := (d.approximationData.index_pair (i := exteriorElement c p d) (x :=∞) far_free).1 (((d.approximationData.paired_iff_quotients_eq _ _).1 b).trans k)
    exact (show x ∈ exteriorSet from l) (image_mono (prod_mono (closedBall_subset_ball (by norm_num)) (closedBall_subset_ball (by norm_num [outerRadius]))) m)
  by_contra z
  obtain h|⟨C, X, c', u, t, w, r, k, v⟩ := p.view y z
  rotate_left
  · exact e (identified_with_infinity c p d r w c' k v t u)
  obtain ⟨y, rfl, w, h⟩ := h
  have u : 1<‖y.1‖ := by linarith
  have k := d.approximationData.quotients_agree (d.extends_initialIdentification.maps (p.landing.identity_on_annulus c _ w)); replace k := ((d.approximationData.paired_iff_quotients_eq _ _).1 b).trans k.symm
  rcases (d.nullDecomposition.eq x _).1 k with rfl|⟨i, a, g⟩
  · have m := Rect.mem_closed.mp m |>.1; linarith
  by_cases j : ↑i ∈ (p.landing.initialStage c).collapseSets
  · rcases p.landing.mem_collapseSets c _ j with j|j
    · exact not_le_of_gt u (Rect.mem_closed.mp (show point y∈ innerSet from j ▸ g)).1 -- cast precision
    apply e; exact ((d.approximationData.quotients_eq_iff_accesses (i := exteriorElement c p d) (x :=∞) far_free _).2 (Or.inl ⟨point y, show point y ∈ exteriorSet from j ▸ g, d.extends_initialIdentification.maps (p.landing.identity_on_annulus c _ w)⟩)).symm
  exact not_le_of_gt u ((mem_initialBand y).1 (p.landing.initial_remainder c ▸ d.subset_initial_remainder (show i.val ∈ d.collapseFamily \ _ from ⟨i.prop, j⟩) g)).1

def protectedSubset := strip (5/4) (5/2) innerRadius
lemma subset_annulus : protectedSubset ⊆ outerAnnulus :=
    annulus_mono (by norm_num) (by norm_num) (by norm_num [innerRadius, outerRadius])

lemma disjoint_collapseFamily : Disjoint protectedSubset (⋃ i, d.collapseSet i) := by
  apply disjoint_iUnion_right.mpr; intro i
  apply disjoint_left.mpr; rintro y ⟨t, h, rfl⟩ g
  have q := ((mem_strip t (5/4) (5/2) innerRadius).1 (mem_image_of_mem point h))
  by_cases k : ↑i ∈ (p.landing.initialStage c).collapseSets
  · rcases p.landing.mem_collapseSets c _ k with k|k
    · have m := ((Rect.mem_closed (s := 1) (t := innerRadius)).mp (show point t ∈ innerSet from k ▸ g)).1; linarith [q.1.2]
    exact (show point t ∈ exteriorSet from k ▸ g) (Rect.mem_openBox.mpr ⟨by linarith [q.1.1], lt_of_le_of_lt q.2 (by norm_num [innerRadius, outerRadius])⟩)
  have M : point t ∈ (p.landing.initialStage c).remainingBands := d.subset_initial_remainder (show i.val ∈ d.collapseFamily \ _ from ⟨i.prop, k⟩) g
  have f := ((mem_initialBand t).1 (p.landing.initial_remainder c ▸ M)).1; linarith [q.1.2]

theorem exists_ballPair : ∃ s t :
    Set CompactifiedSpace, BallPair 4 s t ∧ sᶜ ⊆ protectedSubset ∧ t ⊆ protectedSubset := by
  let x : PlaneProduct := ((2, 0), 0)
  have h : point '' (closedBall x (1/4)) ⊆ protectedSubset := by
    refine image_mono fun y v => ⟨?_,?_⟩
    · have h : ‖x.1‖= 2 := by norm_num [x, Prod.norm_def]
      have k : dist x.1 y.1 ≤ 1/4 := (le_max_left ..).trans (mem_closedBall'.mp v)
      constructor
      · apply mem_closedBall_zero_iff.mpr; linarith [dist_triangle_left (0 : Plane) y.1 x.1, dist_zero_right y.1, dist_zero_right x.1, dist_zero_left y.1, dist_comm y.1 x.1]
      rw [mem_ball_zero_iff]; have k' := abs_le.mp ((abs_norm_sub_norm_le x.1 y.1).trans k); linarith [k'.2]
    apply mem_closedBall_zero_iff.mpr; have i : dist y.2 0 ≤ 1/4 := (le_max_right ..).trans (mem_closedBall.mp v)
    rw [dist_zero_right] at i; exact i.trans (by norm_num [innerRadius])
  let g := ((IsometryEquiv.addLeft x).toHomeomorph).onePointCongr
  have f : g '' (point '' ball (0 : PlaneProduct) (1/4)) = point '' ball x (1/4) := by
    rw [show g '' (point '' _) = point '' ((IsometryEquiv.addLeft x).toHomeomorph '' ball (0 : PlaneProduct) (1/4)) from ?hh]
    case hh => rw [image_image, image_image]; rfl
    rw [show (IsometryEquiv.addLeft x).toHomeomorph '' _ = _ from (IsometryEquiv.addLeft x).image_ball (0 : PlaneProduct) (1/4)]
    simp
  have l : g '' (point '' Metric.sphere (0 : PlaneProduct) (1/4)) = point '' Metric.sphere x (1/4) := by
    rw [show g '' (point '' _) = point '' ((IsometryEquiv.addLeft x).toHomeomorph '' sphere (0 : PlaneProduct) (1/4)) from ?hh]
    case hh => rw [image_image, image_image]; rfl
    rw [show (IsometryEquiv.addLeft x).toHomeomorph '' _ = _ from (IsometryEquiv.addLeft x).image_sphere (0 : PlaneProduct) (1/4)]
    simp
  let e := (Point.inversionHomeomorph PlaneProduct).trans g
  have u : e '' (point '' closedBall (0 : PlaneProduct) (1/4 : ℝ)⁻¹) = (point '' ball x (1/4))ᶜ := by
    change (⇑g ∘ ⇑(Point.inversionHomeomorph PlaneProduct)) '' _ = _; rw [image_comp, Point.image_compl_ball _ (by norm_num), inv_inv, Homeomorph.image_compl, f]
  have E : e '' (point '' Metric.sphere (0 : PlaneProduct) (1/4 : ℝ)⁻¹) = point '' Metric.sphere x (1/4) := by
    change (⇑g ∘ ⇑(Point.inversionHomeomorph PlaneProduct)) '' _ = _; rw [image_comp, Point.invert_shell _ (by norm_num), inv_inv, l]
  let p := (1/4 : ℝ)⁻¹
  have N : BallPair 4 (closedBall (0 : PlaneProduct) p) (Metric.sphere (0 : PlaneProduct) p) := by
    rw [← frontier_closedBall _ (by unfold p; norm_num : p ≠ 0)]; exact BallPair.convex finrank_planeProduct (convex_closedBall ..) (isCompact_closedBall ..)
      ⟨0, by rw [interior_closedBall _ (by unfold p; norm_num : p ≠ 0)]; exact mem_ball_self (by norm_num [p])⟩
  refine ⟨_, _, ((N.image (f := point) OnePoint.continuous_coe.continuousOn OnePoint.coe_injective.injOn).image e.continuous.continuousOn e.injective.injOn),?_, E.symm ▸ ((image_mono sphere_subset_closedBall).trans h)⟩
  rw [u, compl_compl]; exact (image_mono ball_subset_closedBall).trans h

-- pick the actual inside homeomorphism using the above plug *factory*
include p c
omit d in
lemma exists_relative_homeomorph (F : Refinable f) : ∃ e :
    CompactifiedSpace ≃ₜ CompactifiedSpace, EqOn e id protectedSubset ∧
    MapsTo e (Rect.closed (3/2) (1/2)) (O) := by
  obtain ⟨d⟩ := RefinementSystem.have_tableau (p.landing.initialStage c) F
  obtain ⟨s, t, x, a, b⟩ := exists_ballPair
  obtain ⟨f, v, r⟩ := d.approximationData.exists_relative_displacement 4 x a b ((isCompact_strip ..).isClosed) (disjoint_collapseFamily c p d)
    (fun a t => d.extends_initialIdentification.maps (p.landing.identity_on_annulus c _ (subset_annulus t)))
    ((Rect.compact ..).isClosed) p.isOpen (fun _ x _ => p.mem_protectedRegion c d x)
  exact ⟨f, v, r⟩
end ProtectedRegion
end
end GeometricTopology.TorusSubdivision

end

end OAI
