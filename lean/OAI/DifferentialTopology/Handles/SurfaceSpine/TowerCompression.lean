module

public import OAI.DifferentialTopology.Handles.SurfaceSpine.ImmersionImages
public import OAI.DifferentialTopology.Handles.TowerModel.Realization

/-! Reduction of the tower compression criterion to the surfaces and their attaching collars. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.SurfaceSpine
open GeometricTopology.EmbeddedArc GeometricTopology.SmoothEmbedding
open scoped ContDiff unitInterval

open GeometricTopology.TorusEmbedding (TorusParametrization)
open GeometricTopology.TorusCompression (attachingImage)
open TowerModel (SupportsTower AgreesOnCollar CompressionCriterion collaredSupport scaleNormal)
open DifferentialTopology.Handles.Tower (attach)

variable {U K S : Set complexTwoSpace}
lemma preconnected_union_of_meeting {α : Type} {w : Set α} {f : α → Set complexTwoSpace}
    (h : w.Finite)
    (p : IsPreconnected K) (t :∀ i ∈ w, IsPreconnected (f i)) (c :∀ i ∈ w, (K ∩ f i).Nonempty) :
     IsPreconnected (K ∪⋃i ∈ w, f i) := by
 induction w, h using Set.Finite.induction_on with
 | empty => simpa using p
 | @insert i w _ _ v =>
    rw[biUnion_insert, union_left_comm]
    obtain ⟨x, u, b⟩ := c i (mem_insert ..)
    exact (t i (mem_insert ..)).union x b (Or.inl u) (v
       (fun _ k => t _ (mem_insert_of_mem _ k)) (fun _ k => c _ (mem_insert_of_mem _ k)))

lemma preconnected_surface_image (t : FramedSurface) : IsPreconnected t.image :=
 t.sites.isPreconnected_surface.image _ t.continuousOn_parametrization

lemma preconnected_stage_support {m : StageType} (r : TowerStage m) : IsPreconnected r.support := by
 by_cases e : m =.partiallyCapped
 · rw[r.support_eq_caps_union e]
   exact preconnected_union_of_meeting r.surface.sites.finite (preconnected_surface_image _) (fun _ _ => preconnected_surface_image _) (fun p u =>
      (r.contact e u) ▸ ⟨_, FramedCircle.circle_mem_image _ 1⟩)
 rw [r.support_of_single_sheet e]; exact preconnected_surface_image _
variable {x : Tower}
lemma preconnected_support (u : x.Admissible) : IsPreconnected x.support := by
 induction x with
 | terminal => apply FramedCircle.isPreconnected_image
 | attach r h ih =>
   rw [Tower.support, ← biUnion_univ]
   exact preconnected_union_of_meeting finite_univ (preconnected_stage_support _)
     (fun i _ => ih _ (u.sub _))
     (fun i _ => (u.contact i) ▸ ⟨_, FramedCircle.circle_mem_image _ 1⟩)

variable {p : TorusParametrization}

lemma preconnected_collarFootprint : IsPreconnected TowerModel.collarFootprint := by
 have h : 1<Module.rank ℝ ℂ := by simp
 exact (isPreconnected_sphere h 0 1).prod isPreconnected_closedBall

lemma boundary_subset_roots (m : AgreesOnCollar p x.attachingBoundary.chart) :
    x.attachingBoundary.support ⊆ attachingImage p := by
 rw[FramedCircle.support, ← TowerModel.root_eq m]
 exact image_mono (fun _ u => GeometricTopology.TorusEmbedding.cap_in (TowerModel.collar_subset_cap u))

lemma connected_collaredSupport (u : x.Admissible)
    (m : AgreesOnCollar p x.attachingBoundary.chart) : IsConnected (collaredSupport p x) := by
 let d := FramedCircle.circle_mem_image x.attachingBoundary 1
 exact ⟨⟨_, Or.inr (x.inlet_subset d)⟩, (preconnected_collarFootprint.image _ p.smooth_embedding.cont).union _
     (boundary_subset_roots m d) (x.inlet_subset d) (preconnected_support u)⟩

lemma inessentialNeighborhood_ball (m : AgreesOnCollar p x.attachingBoundary.chart)
    (l : Disjoint (attachingImage p) x.interiorSupport)
    (s : collaredSupport p x ⊆ U)
    (q : HasInessentialNeighborhood U x.support) (o : IsOpen U) : HasInessentialNeighborhood U (collaredSupport p x) := by
 refine HasInessentialNeighborhood.union (TowerModel.isCompact_roots _) x.compact_support ?_ ?_ q
 · rw[x.support_eq_union, inter_union_distrib_left,
      disjoint_iff_inter_eq_empty.mp l, empty_union,
      inter_eq_self_of_subset_right (boundary_subset_roots m)]
   exact x.attachingBoundary.isPreconnected_image

 let g : ℝ×complexTwoSpace → complexTwoSpace := fun z => scaleNormal (1-z.1) z.2
 have u : MapsTo g (timeInterval ×ˢ TowerModel.collarFootprint) TowerModel.collarFootprint := by
    rintro ⟨t, y⟩ ⟨h, d, e⟩
    refine ⟨d, mem_closedBall_zero_iff.mpr ?_⟩
    change ‖(1-t) • y.2‖ ≤ _
    rw[norm_smul_of_nonneg (by linarith[h.2] : 0 ≤ 1-t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith[h.1])).trans (mem_closedBall_zero_iff.mp e)
 refine HasInessentialNeighborhood.of_homotopic_image (s := p ∘ scaleNormal 0) TowerModel.isCompact_collarFootprint o p.smooth_embedding.inj
    ⟨p ∘ g, p.smooth_embedding.cont.comp (by dsimp[g, scaleNormal]; fun_prop) u,
        (mapsTo_iff_image_subset.mpr (subset_union_left.trans s)).comp u,
        by simp[g, scaleNormal, EqOn], by simp[g, scaleNormal, EqOn], by simp⟩
    (q.mono ?_ .rfl)
 have k : p '' attachingCircle ⊆ x.support := (TowerModel.root_eq m).symm ▸ x.inlet_subset
 rintro _ ⟨y, u, rfl⟩; exact k (mem_image_of_mem _ (TowerModel.rescale_zero u))

/-- Prescribing the initial positions of arcs at a finite set of marked points. -/
def CompressibleRelativeTo (Z A : Set complexTwoSpace) : Prop :=
   ∀ M ⊆ Z, M.Finite → ∃ S, Compression A S ∧ HasGraphNeighborhood S ∧ M ⊆ S

abbrev outgoingCircle (t : FramedSurface) (i : t.Outlet) := (t.outgoingBoundary i).support

def SurfaceCompression : Prop :=
  ∀ (t : FramedSurface) (M : Set complexTwoSpace), M ⊆ t.attachingBoundary.support → M.Finite →
     ∃ S : Set complexTwoSpace, IsCompact S ∧ HasGraphNeighborhood S ∧ M ⊆ S ∧
        (∀ i, (S ∩ outgoingCircle t i).Finite) ∧ Compression t.image (S ∪ ⋃i, outgoingCircle t i)

lemma outgoingCircle_inter_subset (t : FramedSurface) {i j : t.Outlet} (h : i ≠ j) :
 outgoingCircle t i ∩ outgoingCircle t j ⊆ {(t.outgoingBoundary i).circle 1} := by
 simp only [outgoingCircle, FramedCircle.image_eq_range_circle]
 rintro _ ⟨⟨x, rfl⟩, y, e⟩
 obtain ⟨f, u⟩ := FramedSurface.outlet_overlap e.symm
 have d : i.2 ≠ j.2 := mt (Prod.ext f) h
 have l : x = 1 := by cases q : i.2<;>cases v : j.2<;>simp_all [TorusFactor.coordinateCircle, TorusFactor.permute]
 rw [l]; rfl

variable {t : FramedSurface}

/-- Relative compression of attached towers meeting only at the outgoing circles. -/
lemma compressible_union_at_exits (leaf : SurfaceCompression)
   (J : t.Outlet → Set complexTwoSpace)
   (h :∀ i, CompressibleRelativeTo (outgoingCircle t i) (J i))
   (e :∀ i, t.image ∩ J i = outgoingCircle t i)
   (x :∀ i j, i ≠ j → J i ∩ J j ⊆ t.image) :
      CompressibleRelativeTo t.attachingBoundary.support (t.image ∪⋃i, J i) := by
 intro M k f
 obtain ⟨S, b, d, a, v, w⟩ := leaf t M k f
 let y (i : t.Outlet) := insert ((t.outgoingBoundary i).circle 1) (S ∩ outgoingCircle t i)
 choose L g l m using fun i => h i (y i) (insert_subset_iff.mpr ⟨FramedCircle.circle_mem_image .., inter_subset_right⟩)
      ((v i).insert _)
 have b' := Compression.iUnion_of_overlaps g (fun i j u z t' => m i (Or.inl ((outgoingCircle_inter_subset t u)
      (show z ∈ outgoingCircle t i ∩ outgoingCircle t j from ⟨(e i).le ⟨x _ _ u t', t'.1⟩, (e j).le ⟨x _ _ u t', t'.2⟩⟩))))
 refine ⟨_, w.union_of_intermediate b' S b subset_union_left ?_ ?_ ?_, d.union (HasGraphNeighborhood.iUnion l),
      a.trans subset_union_left⟩
 · rw [inter_iUnion]; simp_rw [e]; exact subset_union_right
 · exact union_subset_union Subset.rfl (iUnion_mono fun i => (e i).symm.le.trans inter_subset_right)
 rw[inter_iUnion]; exact iUnion_mono fun i z u => m i (Or.inr
   ⟨u.1, (e i).le ⟨w.contained (Or.inl u.1), u.2⟩⟩)

lemma CompressibleRelativeTo.compressible_relative_image (leaf : SurfaceCompression)
    (t : FramedSurface) (u : t.sites.sites =∅) :
    CompressibleRelativeTo t.attachingBoundary.support t.image := by
 intro M q f
 obtain ⟨S, k, d, w, j, y⟩ := leaf t M q f
 have := FramedSurface.no_ports u
 simp only [iUnion_of_empty, union_empty] at y
 exact ⟨_, y, d, w⟩

variable {m : StageType} {r : TowerStage m}
-- following the same induction as for TowerStage.propagationPiece
lemma CompressibleRelativeTo.compressible_iterated_union (leaf : SurfaceCompression)
    {C : r.Outlet → Set complexTwoSpace}
    (c :∀ i, CompressibleRelativeTo (r.outletCircle i).support (C i) ∧ (r.outletCircle i).support ⊆ C i)
    (j :∀ i, r.support ∩ C i ⊆ (r.outletCircle i).support)
    (d : Pairwise (fun i k => C i ∩ C k ⊆ r.support)) :
    CompressibleRelativeTo r.surface.attachingBoundary.support (r.support ∪⋃i, C i) := by
  classical
  let Y (i : r.surface.Outlet) := if h : IsFreeFactor m i.2 then C ⟨i, h⟩ else (r.cap i.1).image
  have w (i : r.Outlet) : (r.outletCircle i).support ⊆ r.surface.image := (r.surface.outgoingBoundary_subset_interior i.val).trans sdiff_subset
  have l :∀ p : r.surface.sites.sites, m =.partiallyCapped → (r.cap p).image ⊆ r.support := fun p e =>
    (r.caps e p.prop).trans r.nostrict
  have m'(i : r.surface.Outlet) : Y i ⊆ r.support ∪⋃i, C i := by
     unfold Y
     split
     · rename_i h; exact (subset_iUnion C _).trans subset_union_right
     rename_i h; exact (l i.1 (stage_and_factor_of_not_isFreeFactor h).1).trans subset_union_left
  have y0 (i : r.Outlet) : Y i.val = C i := by
     unfold Y; rw[dite_eq_left i.property]
  have yeq : supportWithOutlets r.surface Y = r.support ∪⋃i, C i := by
     refine Subset.antisymm (union_subset (r.body.trans subset_union_left) (iUnion_subset m')) ?_
     rintro x ((j|⟨e, p, u, k⟩)|t)
     · left; exact j

     · refine Or.inr (mem_iUnion.mpr ⟨(⟨p, u⟩, TorusFactor.first),?_⟩)
       have n :¬ IsFreeFactor m TorusFactor.first := by rw[e]; simp[IsFreeFactor]
       unfold Y; rw[dite_eq_right n]; exact k.1
     obtain ⟨i, q⟩ := mem_iUnion.mp t; exact Or.inr (mem_iUnion.mpr ⟨i.val, by rw[y0]; exact q⟩)
  have s0 : ∀ i, CompressibleRelativeTo (r.surface.outgoingBoundary i).support (Y i) ∧ (r.surface.outgoingBoundary i).support ⊆ Y i := by
    rintro ⟨p, s⟩
    unfold Y
    split
    · rename_i h; exact c ⟨(p, s), h⟩
    rename_i h
    obtain ⟨e, rfl⟩ := stage_and_factor_of_not_isFreeFactor h
    rw[show (r.surface.outgoingBoundary (p, TorusFactor.first)).support = (r.cap p).attachingBoundary.support from (r.boundaryMatches e p).framedCircle_image_eq.symm]
    exact ⟨CompressibleRelativeTo.compressible_relative_image leaf _ (r.capsHaveNoSites e _ p.prop), FramedSurface.attachingBoundary_subset_image _⟩

  have s1 (i) : r.surface.image ∩ Y i = (r.surface.outgoingBoundary i).support := by
     refine Subset.antisymm ?_ (subset_inter ((r.surface.outgoingBoundary_subset_interior i).trans sdiff_subset) (s0 i).2)
     obtain ⟨p, s⟩ := i; unfold Y
     split
     ·rename_i h
      exact (inter_subset_inter_left _ r.body).trans (j ⟨(p, s), h⟩)
     rename_i h
     obtain ⟨e, rfl⟩ := stage_and_factor_of_not_isFreeFactor h
     exact le_of_eq ((r.contact e p.prop).trans (r.boundaryMatches e p).framedCircle_image_eq)
  rw [←yeq]
  refine compressible_union_at_exits leaf Y (fun _ => (s0 _).1) s1 ?_
  have yC (i : r.Outlet) (k : r.surface.Outlet) (n : i.val ≠ k) : C i ∩ Y k ⊆ r.surface.image := by
     intro x q

     suffices v : x ∈ r.support from w _ (j i ⟨v, q.1⟩)
     unfold Y at q
     split at q
     · rename_i h
       exact @d i ⟨k, h⟩ (mt (congr_arg _) n) _ q
     rename_i h; exact l k.1 (stage_and_factor_of_not_isFreeFactor h).1 q.2
  rintro ⟨p, i⟩ ⟨q, k⟩ n
  by_cases u : IsFreeFactor m i
  · rw[y0 ⟨(p, i), u⟩]; exact yC ⟨_, u⟩ _ n
  by_cases v : IsFreeFactor m k
  · rw[y0 ⟨(q, k), v⟩, inter_comm]; exact yC ⟨_, v⟩ _ n.symm
  obtain ⟨e, rfl⟩ := stage_and_factor_of_not_isFreeFactor u
  obtain ⟨-, rfl⟩ := stage_and_factor_of_not_isFreeFactor v
  unfold Y; rw[dite_eq_right u, dite_eq_right v]
  exact (r.border e p.prop q.prop (fun e => n (Prod.ext (Subtype.ext e) rfl)))

lemma graphNeighborhood_circle (g : FramedCircle) : HasGraphNeighborhood g.support := by
 have e : g.support = (g.circle ∘ circleParam) '' GeometricTopology.EmbeddedArc.parameterInterval := by
    rw[g.image_eq_range_circle]
    refine Subset.antisymm ?_ (by rw [image_comp]; exact image_subset_range _ _)
    rintro x ⟨y, rfl⟩
    obtain ⟨t, v, rfl⟩ := circleParam_Ico 0 y
    exact ⟨t, ⟨v.1, by linarith[v.2]⟩, rfl⟩
 rw[e]
 apply graphNeighborhood_of_immersed isCompact_Icc
 intro x _
 have v : ImmersionAt circleInPlane (circleParam x) := by
    refine LeftInverseGerm.immersionAt (g := fun z => radialDirection z.1)
      ⟨?_, ?_, Eventually.of_forall (fun y => radialDirection_at y)⟩
    · unfold circleInPlane; fun_prop
    · exact (SmoothAt.fst _).thenComp (SmoothAt.radialDirection_smoothAt (unitSphere.ne (circleParam x)))
 exact ⟨_, (localDiffeoAt_circleParam x).toImmersionAt.join (v.join
      (g.diffeoOn.embeddingOn.immersionAt _ (circleInPlane_attachingCircle _))), EventuallyEq.rfl⟩

lemma compressible_relative_support (leaf : SurfaceCompression) (h : x.Admissible) :
    CompressibleRelativeTo x.attachingBoundary.support x.support := by
 induction x with
 | terminal g => exact fun _ u _ => ⟨_, Compression.refl g.isCompact_image, graphNeighborhood_circle _, u⟩
 | attach r z ih =>
   refine CompressibleRelativeTo.compressible_iterated_union leaf (C := fun i => (z i).support) ?_ ?_ ?_
   · intro i; rw[←(h.entry i).framedCircle_image_eq]
     exact ⟨ih _ (h.sub _), (z i).inlet_subset⟩
   · intro i; rw [←(h.entry i).framedCircle_image_eq, h.contact]
   exact fun _ _ => h.sibling_inter_subset

def CollarCompression : Prop :=
    ∀ p : TorusParametrization, Compression (attachingImage p) (p '' attachingCircle)

theorem compress_tower_of_surface_and_collar (l : SurfaceCompression) (a : CollarCompression) :
    CompressionCriterion := by
 intro U x p o h d u q w
 obtain ⟨S, b, v,-⟩ := compressible_relative_support l h ∅ (empty_subset _) (finite_empty)
 have t : Compression (collaredSupport p x) S := by
    have m : p '' attachingCircle = x.attachingBoundary.support := TowerModel.root_eq d
    have z := (a p).union_of_intermediate b ∅ isCompact_empty (empty_subset _)
       (by rw[m, x.support_eq_union, inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp q, empty_union];
           exact inter_subset_right)
       (m ▸ x.inlet_subset.trans subset_union_right) (by simp)
    simpa using z
 exact inessential_of_compression t v (inessentialNeighborhood_ball d q u w o) (connected_collaredSupport h d)

end DifferentialTopology.Handles.SurfaceSpine

end

end

end OAI
