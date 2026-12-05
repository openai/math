module

public import OAI.DifferentialTopology.Handles.ExteriorCollar

/-! Choosing disjoint neighborhoods for the pairs of outgoing circles of a stage. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace FramedSurface
variable (t : FramedSurface) (p : t.sites.sites)
def thickenedTorusMap : thickenedTorus → t.sites.ambientSurface× ℂ :=
    Prod.map (t.sites.torusInclusion p) id
def torusChart : thickenedTorus → complexTwoSpace := t.chart ∘ t.thickenedTorusMap p
def outgoingCircles : Set complexTwoSpace :=⋃u : TorusFactor, (t.outgoingBoundary (p, u)).support

lemma thickenedTorusMap_diffeoOn : DiffeoOn (t.thickenedTorusMap p) (axes ×ˢ (univ : Set ℂ)) :=
  ((t.sites.diffeoOn_torusInclusion p.property).mono (axes_subset_puncturedTorus.trans puncturedTorus_subset_chart)).prodMap <| DiffeoOn.id _
lemma thickenedTorusMap_maps {x : twoTorus} (m : x ∈ axes) : t.thickenedTorusMap p
    (x, 0) ∈ t.sites.zeroSection :=
  ⟨t.sites.torus_mem_surface p.prop _ (axes_subset_puncturedTorus m), rfl⟩
lemma torusChart_outgoingCircles {x} (m : x ∈ axes) : t.torusChart p
    (x, 0) ∈ t.outgoingCircles p := by
 obtain ⟨r, y, rfl⟩ := mem_axes_iff.mp m
 refine mem_iUnion.mpr ⟨r,?_⟩
 have z := (t.outgoingBoundary (p, r)).circle_mem_image y
 rw[t.circle_outgoingBoundary] at z
 exact z

/-- The complement of the surface near the two outgoing circles in torus coordinates. -/
lemma local_complement_iff {N : Set complexTwoSpace} (o : IsOpen N) (u : t.outgoingCircles p ⊆ N) :
   ∀ᶠδ in 𝓝 (0:ℝ),
    DiffeoOn (t.torusChart p) (thickenedAxes δ) ∧
     ∀ x ∈ thickenedAxes δ, t.torusChart p x ∈ N\t.image ↔ x.2 ≠ 0 := by
 obtain ⟨O, a, g, b⟩ := t.diffeoOn.extends_to_open t.sites.isCompact_zeroSection
 have e:∀ᶠδ in 𝓝 (0:ℝ),∀x∈thickenedAxes δ, t.thickenedTorusMap p x∈O ∧ t.torusChart p x∈N:= by
   apply eventually_on_product isCompact_axes
   intro x m
   have h := ((t.thickenedTorusMap_diffeoOn p).localDiffeoAt _ (show (x, 0) ∈ _ from ⟨m, trivial⟩))
   exact (h.smoothAt.continuousAt.eventually (a.eventually_mem <| g (t.thickenedTorusMap_maps p m))).and
        ((h.join (t.diffeoOn.localDiffeoAt _ (t.thickenedTorusMap_maps p m))).smoothAt.continuousAt.eventually
          (o.eventually_mem (u (t.torusChart_outgoingCircles p m))))
 filter_upwards[e] with δ k
 refine ⟨((t.thickenedTorusMap_diffeoOn p).mono <| prod_mono Subset.rfl (subset_univ _)).join b
    (fun _ j => (k _ j).1), fun x i =>?_⟩

 rw[Set.mem_sdiff, and_iff_right (k _ i).2, t.image_eq]
 refine not_iff_not.mpr ⟨fun ⟨_, w, e⟩ =>?_, fun z => ⟨t.thickenedTorusMap p x, ⟨(t.thickenedTorusMap_maps p i.1).1, z⟩, rfl⟩⟩
 exact (show t.thickenedTorusMap p x ∈ t.sites.zeroSection from b.injOn (g w) (k _ i).1 e ▸ w).2
end FramedSurface

lemma outerCollar_eq {δ : ℝ} (l : δ<1) (r : TorusFactor) (χ : thickenedTorus → complexTwoSpace) :
   outerCollar (χ ∘ r.outletCoordinates) (1-δ) = (χ ∘ r.radialCylinder) '' cylinderOver (Ioc 0 δ) := by
 rw[outerCollar, onto_halfOpenAnnulus (sub_pos.mpr l), sub_sub_cancel, ←image_comp]
 apply EqOn.image_eq
 exact fun ⟨x, t⟩ m => congr_arg χ <| r.chart_rescale_circle (m.2.2.trans_lt l) x

/-- Outgoing circles of an uncapped stage. -/
def TowerStage.uncappedOutlet (r : TowerStage .uncapped) (p : r.surface.sites.sites)
    (u : TorusFactor) : r.Outlet :=
    ⟨(p, u), Or.inl rfl⟩

namespace TowerStage
variable (r : TowerStage .uncapped) (p : r.surface.sites.sites)
lemma outlet_chart_eq (u : TorusFactor) :
    (r.outletCircle (r.uncappedOutlet p u)).chart = r.surface.torusChart p ∘ u.outletCoordinates := by
 rw[outletCircle, FramedSurface.outgoingBoundary_eq, r.freeFactorUntwisted _ (Or.inl rfl)]
 simp [uncappedOutlet, FramedSurface.torusChart, HandleSites.outletChart, FramedSurface.thickenedTorusMap, comp_assoc]
end TowerStage

namespace Tower
variable {r : TowerStage .uncapped} {h : r.Outlet → Tower} {g : FramedCircle}
/-- Union of the tower supports attached at the two circles of a handle. -/
def oppositeSupports (h : r.Outlet → Tower) (p : r.surface.sites.sites) : Set complexTwoSpace :=
    ⋃u : TorusFactor, (h (r.uncappedOutlet p u)).support

namespace Admissible
variable (t : (attach r h).Admissible) (p : r.surface.sites.sites)
include t
lemma outgoingCircles_subset : r.surface.outgoingCircles p ⊆ oppositeSupports h p :=
    iUnion_mono fun i =>
    (show SameBoundaryGerm _ (r.surface.outgoingBoundary (p, i)).chart from t.entry (r.uncappedOutlet p i)).framedCircle_image_eq ▸ (h _).inlet_subset
lemma oppositeSupports_inside : oppositeSupports h p ⊆ (attach r h).interiorSupport :=
    iUnion_subset fun i => t.inside (r.uncappedOutlet p i)

variable {N : Set complexTwoSpace}
def CompatibleExtension (g : FramedCircle) (y : Tower) (V : Set complexTwoSpace)
    (l : List StageType) : Prop :=
   y.Admissible ∧ SameBoundaryGerm y.attachingBoundary.chart g.chart ∧ y.interiorSupport ⊆ V ∧ y.HasLevels l

/-- Extend the towers at an uncapped pair while keeping their interiors disjoint. -/
lemma disjoint_opposite_interiors {ps : List StageType}
    (o : IsOpen N) (u : oppositeSupports h p ⊆ N)
    (g :∀ i, (h i).HasLevels ((.uncapped::ps++[.partiallyCapped])++[.partiallyCapped]))
    (l : List StageType) :
   ∃ d : TorusFactor → Tower, (∀ i, CompatibleExtension (r.surface.outgoingBoundary (p, i)) (d i) (N\r.support) (.uncapped::l)) ∧
        Disjoint (d .first).interiorSupport (d .second).interiorSupport := by
 let V := N\r.support
 have eo : IsOpen V := o.sdiff r.compact_support.isClosed

 have m i : (h (r.uncappedOutlet p i)).interiorSupport ⊆ V := subset_sdiff.mpr
    ⟨(h _).nostrict.trans ((subset_iUnion (fun j => (h (r.uncappedOutlet p j)).support) i).trans u), t.interior_disjoint _⟩
 have d i : Disjoint (h (r.uncappedOutlet p i)).attachingBoundary.support V := disjoint_left.mpr
    fun _ k l => l.2 (r.nostrict (t.entry_interiorSupport _ k))
 have b i := (t.sub _).exists_collaredTower_of_pattern (not_leaf_of_depth (g _) (by simp)) (t.entry _)
    (m i) (d i) eo
 have z := r.surface.local_complement_iff p o ((t.outgoingCircles_subset p).trans u)
 rw[←r.support_of_single_sheet (by simp)] at z

 obtain ⟨δ, ⟨a, j, k, e⟩, ⟨c, w, n, f⟩, (s : 0<δ), (h : δ<1), y, q⟩ :=
   ((b TorusFactor.first).and <| (b TorusFactor.second).and <|
       (show ∀ᶠx in 𝓝[>] (0:ℝ), 0<x from self_mem_nhdsWithin).and
       (Eventually.filter_mono nhdsWithin_le_nhds ((eventually_lt_nhds zero_lt_one).and z))).exists

 have mkt : CollarPair a.collar c.collar (r.surface.torusChart p) δ :=
    ⟨eo, s, h, y, q, by rw[j.support_eq, r.outlet_chart_eq, outerCollar_eq h],
      by rw[w.support_eq, r.outlet_chart_eq, outerCollar_eq h],
      by rw[←comp_assoc, ← r.outlet_chart_eq]; exact j.sameBoundary,
      by rw[←comp_assoc, ← r.outlet_chart_eq]; exact w.sameBoundary⟩

 obtain ⟨A, B, lA, lB, gA, gB, free,-, _⟩ := mkt.pairedBoundaryData.exists_paired_inessential_towers mkt.flip.pairedBoundaryData rfl rfl
    (k _ (g _)) (n _ (g _))
    (by rw[e, f]; exact t.apart (by intro h; have k := congrArg (fun v : r.Outlet => v.val.2) h; cases k)) l
 obtain ⟨x, u, z, v, e₁⟩ := (show ExteriorStrip _ A.collar _ _ from lA.symm ▸ j).recover_tower gA (by simp)
 obtain ⟨y, u', z', v', e₂⟩ := (show ExteriorStrip _ B.collar _ _ from lB.symm ▸ w).recover_tower gB (by simp)
 refine ⟨(fun i => match i with | .first => x | .second => y), fun i =>?_, e₁.symm ▸ e₂.symm ▸ free⟩
 cases i
 · exact ⟨u, z, e₁.symm ▸ A.support_subset_ambient, v⟩
 exact ⟨u', z', e₂.symm ▸ B.support_subset_ambient, v'⟩

lemma separate : Pairwise (Disjoint on oppositeSupports h) := by
 intro p q u
 refine disjoint_iUnion_left.mpr fun i => disjoint_iUnion_right.mpr fun j =>?_
 have e : r.uncappedOutlet p i ≠ r.uncappedOutlet q j := fun h => u (congrArg (fun v : r.Outlet => v.val.1) h)
 rw[(h _).support_eq_union, disjoint_union_left]
 refine ⟨t.sibling_interior_disjoint e, ?_⟩
 rw[(h _).support_eq_union, disjoint_union_right]
 refine ⟨((t.sibling_interior_disjoint e.symm).symm.mono_left (h _).inlet_subset),?_⟩
 rw[(t.entry _).framedCircle_image_eq, (t.entry (r.uncappedOutlet q j)).framedCircle_image_eq, TowerStage.outletCircle, TowerStage.outletCircle,
    FramedCircle.image_eq_range_circle, FramedCircle.image_eq_range_circle]
 apply disjoint_left.mpr
 rintro _ ⟨v, rfl⟩ ⟨w, b⟩
 exact u (FramedSurface.outlet_overlap b.symm).1

omit t in
lemma oppositeSupports_closed : IsClosed (oppositeSupports h p) :=
    (isCompact_iUnion fun _ => (h _).compact_support).isClosed
end Admissible

lemma exists_disjoint_neighborhoods {I X : Type}[Finite I][TopologicalSpace X][NormalSpace X]
  {K : I → Set X} {U : Set X}
  (o : IsOpen U) (k :∀ i, IsClosed (K i))
  (m :∀ i, K i ⊆ U)
  (d : Pairwise (Disjoint on K)) :
  ∃ N : I → Set X, (∀ i, IsOpen (N i) ∧ K i ⊆ N i ∧ N i ⊆ U) ∧ Pairwise (Disjoint on N) := by
 set B : I → Set X := fun i =>⋃j ∈ {j|i ≠ j}, K j
 have h i : IsClosed (B i) := (finite_univ.subset (subset_univ _)).isClosed_biUnion (fun j _ => k j)

 choose Y y n g using fun i => normal_exists_closure_subset (k i) (o.sdiff <| h i)
    (subset_sdiff.mpr ⟨m i, disjoint_iUnion₂_right.mpr fun _ w => d w⟩)
 set T : I → Set X := fun i =>⋃j ∈ {j|i ≠ j}, closure (Y j)
 have u i : IsClosed (T i) := (finite_univ.subset (subset_univ _)).isClosed_biUnion (fun _ _ => isClosed_closure)
 refine ⟨fun i => Y i \ T i, fun i => ⟨(y i).sdiff (u i),?_,
    sdiff_subset.trans (subset_closure.trans ((g i).trans sdiff_subset))⟩,
    fun i j (e : i ≠ j) => disjoint_left.mpr ?_⟩
 · exact subset_sdiff.mpr ⟨n i, disjoint_iUnion₂_right.mpr fun j (q : i ≠ j) =>
     disjoint_right.mpr fun _ v t => (g j v).2 (mem_iUnion₂.mpr ⟨i, q.symm, t⟩)⟩
 intro x t w
 exact t.2 (mem_iUnion₂.mpr ⟨j, e, subset_closure w.1⟩)

abbrev cappingPattern : List StageType :=[.uncapped,.uncapped,.partiallyCapped,.partiallyCapped]
variable {x : Tower} {U : Set complexTwoSpace}

theorem Admissible.extend_over_pair {ps : List StageType}
    (o : IsOpen U) (t : x.Admissible) (sub : x.interiorSupport ⊆ U)
    (g : x.HasLevels (.uncapped:: ((.uncapped::ps++[.partiallyCapped])++[.partiallyCapped])))
    (l : List StageType) :
    ∃ y : Tower, y.Admissible ∧ y.interiorSupport ⊆ U ∧ SameBoundaryGerm y.attachingBoundary.chart x.attachingBoundary.chart ∧
       y.HasLevels (.uncapped::.uncapped::l) := by
 obtain ⟨r, h, rfl, v⟩ := exists_attachment_of_depth_cons g
 obtain ⟨N, k, w⟩ := exists_disjoint_neighborhoods o (Admissible.oppositeSupports_closed (h := h))
     (fun p => (t.oppositeSupports_inside p).trans sub) t.separate
 choose Y s d using fun p => t.disjoint_opposite_interiors p (k p).1 (k p).2.1 v l
 let B : r.Outlet → Tower := fun i => Y i.1.1 i.1.2
 have y : Pairwise (fun i j : r.Outlet => Disjoint (B i).interiorSupport (B j).interiorSupport) := by
   intro i j n
   by_cases h : i.1.1 = j.1.1
   · have e : i.1.2 ≠ j.1.2 := fun a => n (Subtype.ext (Prod.ext h a))
     change Disjoint (Y i.1.1 i.1.2).interiorSupport (Y j.1.1 j.1.2).interiorSupport
     rw[h]
     generalize i.val.2 = u at e ⊢
     generalize j.val.2 = v at e ⊢
     cases u <;> cases v; exact (e rfl).elim; exact d _; exact (d _).symm; exact (e rfl).elim
   exact (w h).mono ((s _ _).2.2.1.trans sdiff_subset) ((s _ _).2.2.1.trans sdiff_subset)

 have b : (attach r B).Admissible := Admissible.make (fun _ => (s _ _).1) (fun _ => (s _ _).2.1)
    (fun _ => (subset_sdiff.mp (s _ _).2.2.1).2) y
 refine ⟨_, b,?_,.refl, depth_attach.mpr ⟨rfl, fun _ => (s _ _).2.2.2⟩⟩
 rw[b.interiorSupport_extend]
 exact union_subset ((stageInterior_subset h).trans sub) (iUnion_subset
    fun _ => (s _ _).2.2.1.trans (sdiff_subset.trans (k _).2.2))
end Tower

end DifferentialTopology.Handles

end

end

end OAI
