module

public import OAI.DifferentialTopology.Handles.Towers

/-! Models for a sheet with boundary in a framed circle chart. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma _root_.OAI.DifferentialTopology.EmbeddingOn.frame {X Y : Type}
    [TopologicalSpace X][SmoothRetract X][TopologicalSpace Y][SmoothRetract Y]
     {f : X → Y} {K : Set X}
     (h : EmbeddingOn f K) (k : IsCompact K)
    {x : X} (m : x ∈ K) :
    ∀ᶠy in 𝓝 x, f y∈f '' K ↔ y∈K:=by
 obtain ⟨O, o, a, b⟩ := h.extends_to_open k
 filter_upwards[o.mem_nhds (a m)] with y i
 refine ⟨?_, mem_image_of_mem _⟩
 rintro ⟨z, w, e⟩; rwa[←b.injOn (a w) i e]

variable {g h h' g': FramedCircle} {W U V L : Set complexTwoSpace} {B : Set ℂ}

/-- Local description of a sheet near its framed boundary circle. -/
def BoundaryModel (g : FramedCircle) (W : Set complexTwoSpace) (B : Set ℂ) : Prop :=
   ∀ x∈attachingCircle, ∀ᶠy in 𝓝 x, g.chart y∈W ↔ y∈zeroSlice B
lemma FramedCircle.boundaryModel (g : FramedCircle) : BoundaryModel g g.support unitCircleSet := fun _ i => zeroSlice_unitCircleSet.symm ▸ g.diffeoOn.embeddingOn.frame isCompact_attachingCircle i

lemma BoundaryModel.congrNear (d : BoundaryModel g W B) (a : SameBoundaryGerm h.chart g.chart) :
    BoundaryModel h W B := by
 intro x i; filter_upwards [a.compactOpenNhds i, d x i] with u e b; rwa [e]
lemma BoundaryModel.coincide (d : BoundaryModel g W B)
     (a:∀ z∈g.support,∀ᶠw in 𝓝 z, w∈V ↔ w∈W) : BoundaryModel g V B:=fun _ i=>
  (d _ i).mp ((g.diffeoOn.smoothAt _ i).continuousAt.eventually (a _ (mem_image_of_mem _ i))|>.mono fun _ h k => h.trans k)

lemma FramedSurface.boundaryModel (t : FramedSurface) :
    BoundaryModel t.attachingBoundary t.image closedUnitDisk := by
 intro x hx
 have h : x.1 ∈ unitCircleSet := (zeroSlice_unitCircleSet.symm ▸ hx : x ∈ zeroSlice unitCircleSet).1
 filter_upwards[(t.sites.diffeoOn_thickenedBase_attachingCircle.smoothAt _ hx).continuousAt.eventually
    (t.diffeoOn.embeddingOn.frame t.sites.isCompact_zeroSection (t.sites.thickenedBase_mapsTo_zeroSection hx)),
    continuousAt_fst.eventually (t.sites.open_planeChartSource.mem_nhds <|
      t.sites.puncturedDisk_subset_chart (t.sites.unitCircle_subset_puncturedDisk h))] with v i m
 rw[t.image_eq, t.attachingBoundary_eq, comp_apply, i]
 exact and_congr (t.sites.planeInclusion_mem_surface_iff m) .rfl

/-- The inward side of the framed circle chart avoids the given set. -/
def HasBoundaryModel (g : FramedCircle) (W : Set complexTwoSpace) : Prop :=
   ∀ x∈unitCircleSet, ∀ᶠy in 𝓝 x, ‖y‖<1→diskMap g.chart y∉W

lemma FramedCircle.base_rim (g : FramedCircle) {x : ℂ} (h : x ∈ unitCircleSet) :
    diskMap g.chart x ∈ g.support :=
    mem_image_of_mem g.chart (zeroSlice_unitCircleSet ▸ (show (x, 0) ∈ zeroSlice unitCircleSet from ⟨h, rfl⟩))
lemma boundary_subset_attachingCircle {x : ℂ} (hx : x ∈ unitCircleSet) :
    (x, 0) ∈ attachingCircle :=
    zeroSlice_unitCircleSet ▸ (show (x, 0) ∈ zeroSlice unitCircleSet from ⟨hx, rfl⟩)
lemma FramedCircle.tend (g : FramedCircle) {x : ℂ} (h : x ∈ unitCircleSet) : ContinuousAt
    (diskMap g.chart) x :=
   ((g.diffeoOn.smoothAt _ (boundary_subset_attachingCircle h )).continuousAt.comp (f := fun v => (v, 0))
        (continuousAt_id.prodMk continuousAt_const))

lemma BoundaryModel.hasBoundaryModel (a : BoundaryModel g W B) (b : Disjoint B (ball 0 1)) :
    HasBoundaryModel g W := by
 intro x m
 filter_upwards[(continuousAt_id (x := x)).prodMk continuousAt_const|>.eventually (a _ (boundary_subset_attachingCircle m))] with y i h j
 exact disjoint_left.mp b (i.mp j).1 (mem_ball_zero_iff.mpr h)

lemma FramedCircle.hasBoundaryModel (g : FramedCircle) : HasBoundaryModel g g.support :=
    g.boundaryModel.hasBoundaryModel (disjoint_left.mpr fun _ i j =>
    (mem_ball_zero_iff.mp j).ne (by simpa [unitCircleSet, mem_sphere] using i))

namespace HasBoundaryModel

lemma congrNear (a : HasBoundaryModel g W) (b : SameBoundaryGerm h.chart g.chart) :
    HasBoundaryModel h W := by
 intro x i
 filter_upwards[a x i, (continuousAt_id (x := x)).prodMk continuousAt_const|>.eventually
    (b.compactOpenNhds (boundary_subset_attachingCircle i))] with z u c l
 change h.chart _ ∉ _
 change h.chart (z, 0) = _ at c
 rw[c]; exact u l

lemma union (a : HasBoundaryModel g W) (b : HasBoundaryModel g U) : HasBoundaryModel g (W ∪ U) := by
 intro x i
 filter_upwards[a x i, b x i] with _ l r h e
 exact e.elim (l h) (r h)
lemma iUnion {I : Type}[Finite I] {W : I → Set complexTwoSpace}
    (a :∀ i, HasBoundaryModel g (W i)) : HasBoundaryModel g (⋃i, W i) := by
 intro x i
 filter_upwards[eventually_all.mpr fun j => a j x i] with _ l r w
 obtain ⟨j, e⟩ := mem_iUnion.mp w
 exact l j r e

lemma mono (a : HasBoundaryModel g W) (b : V ⊆ W) : HasBoundaryModel g V := fun _ i =>
   (a _ i).mono fun _ h y z => h y (b z)

lemma of_avoiding_neighborhoods (b :∀ x ∈ g.support, Wᶜ ∈ 𝓝 x) : HasBoundaryModel g W := fun _ i =>
  ((g.tend i).eventually (b _ (g.base_rim i))).mono fun _ h _ => h
lemma disj (c : IsClosed W) (d : Disjoint g.support W) : HasBoundaryModel g W :=
 of_avoiding_neighborhoods fun _ i => c.isOpen_compl.mem_nhds (disjoint_left.mp d i)

end HasBoundaryModel

lemma FramedSurface.hasBoundaryModel (t : FramedSurface) (i : t.Outlet) : HasBoundaryModel
    (t.outgoingBoundary i) t.image := by
 let l := t.sites.outletChart i.1 i.2 (t.outletRotation i)
 intro x h
 have m := t.diffeoOn.embeddingOn.frame t.sites.isCompact_zeroSection ((t.sites.outletChart_maps i.2 i.1.prop (a := t.outletRotation i)) (boundary_subset_attachingCircle h))
 have s : SmoothAt l (x, 0) := (t.sites.outletChart_diffeoOn i.2 i.1.prop (t.smoothTwists _ i.1.prop i.2)).smoothAt _ (boundary_subset_attachingCircle h)
 filter_upwards[(continuousAt_id (x := x)).prodMk continuousAt_const|>.eventually
     (s.continuousAt.eventually m)] with v p e w
 rw[t.image_eq, t.outgoingBoundary_eq] at w
 have r : (l (v, 0)).2 = 0 := (p.mp w).2
 rw[show l _ = _ from t.sites.outletChart_base ..] at r
 have := i.2.injective_signedDistance ((Complex.ofReal_eq_zero.mp r).trans i.2.signedDistance_zero.symm)
 exact e.ne (sub_eq_zero.mp this).symm

/-- Disjointness of the interiors near the boundaries of two framed circles. -/
def OppositeCollars (g h : FramedCircle) : Prop :=
   ∀ x∈unitCircleSet,∀ y∈unitCircleSet, ∀ᶠv in 𝓝 (x,y),
     ‖v.1‖<1 → ‖v.2‖<1 → diskMap g.chart v.1 ≠ diskMap h.chart v.2

namespace OppositeCollars

lemma sym (a : OppositeCollars g h) : OppositeCollars h g := fun x i y j =>
    (continuous_swap.continuousAt (x := (x, y))|>.eventually (a y j x i)).mono
      fun _ d l p => (d p l).symm

lemma disj (d : Disjoint g.support h.support) : OppositeCollars g h := by
 intro x i y j
 have q : diskMap g.chart x ≠ diskMap h.chart y := fun e =>
    disjoint_left.mp d (g.base_rim i) <| e.symm ▸ h.base_rim j
 have c : ContinuousAt (diskMap g.chart ∘ Prod.fst) (x, y) :=
   ContinuousAt.comp (f := Prod.fst) (x := (x, y)) (g.tend i) continuousAt_fst
 have c': ContinuousAt (diskMap h.chart ∘ Prod.snd) (x, y) :=
    ContinuousAt.comp (f := Prod.snd) (x := (x, y)) (h.tend j) continuousAt_snd
 exact ((c.sub c').eventually_ne (sub_ne_zero.mpr q)).mono fun _ z _ _ => sub_ne_zero.mp z

lemma congrNear (a : OppositeCollars g h) (b : SameBoundaryGerm g'.chart g.chart)
    (c : SameBoundaryGerm h'.chart h.chart) : OppositeCollars g' h' := by
 intro x i y j
 filter_upwards[a _ i _ j, (continuousAt_fst (p := (x, y))).prodMk continuousAt_const|>.eventually
    (b.compactOpenNhds (boundary_subset_attachingCircle i)), continuousAt_snd.prodMk continuousAt_const|>.eventually
    (c.compactOpenNhds (boundary_subset_attachingCircle j))] with _ h d e u v w
 exact h u v (d.symm.trans <| w.trans e)
end OppositeCollars

lemma FramedSurface.outlet_overlap {t : FramedSurface} {i j : t.Outlet}
    {x y} (h : (t.outgoingBoundary i).circle x = (t.outgoingBoundary j).circle y) :
    i.1 = j.1 ∧ i.2.coordinateCircle x = j.2.coordinateCircle y := by
 rw [circle_outgoingBoundary, circle_outgoingBoundary] at h
 have := t.embeddingOn_parametrization.injOn (t.sites.axisCircles_subset_interior (t.sites.generatingCircle_axisCircles i.1.prop i.2 x)).1
      (t.sites.axisCircles_subset_interior (t.sites.generatingCircle_axisCircles j.1.prop j.2 y)).1 h
 obtain ⟨a, b⟩ := t.sites.torusInclusion_eq i.1.prop j.1.prop
    (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes i.2 x)))
    (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes j.2 y))) this
 exact ⟨Subtype.ext a, b⟩

lemma FramedSurface.face (t : FramedSurface) {i j : t.Outlet} (n : i ≠ j) : OppositeCollars
    (t.outgoingBoundary i) (t.outgoingBoundary j) := by
 by_cases e : i.2 = j.2
 · apply OppositeCollars.disj
   refine disjoint_left.mpr ?_
   rw [(t.outgoingBoundary i).image_eq_range_circle, (t.outgoingBoundary j).image_eq_range_circle]
   rintro _ ⟨x, rfl⟩ ⟨y, h⟩
   exact n (Prod.ext (outlet_overlap h.symm).1 e)
 let a := t.sites.outletChart i.1 i.2 (t.outletRotation i)
 let b := t.sites.outletChart j.1 j.2 (t.outletRotation j)
 intro x c y d
 obtain ⟨O, o, p, r⟩ := t.diffeoOn.extends_to_open t.sites.isCompact_zeroSection
 have u:∀ᶠz in 𝓝 x, a (z,0)∈O:=
  (continuousAt_id.prodMk continuousAt_const (x := x)).eventually <|
    ((t.sites.outletChart_diffeoOn i.2 i.1.prop (t.smoothTwists _ i.1.prop i.2)).smoothAt _ (boundary_subset_attachingCircle c)).continuousAt.eventually
      (o.mem_nhds (p (t.sites.outletChart_maps i.2 i.1.prop (boundary_subset_attachingCircle c))))
 have v:∀ᶠz in 𝓝 y, b (z,0)∈O:=
  (continuousAt_id.prodMk continuousAt_const (x := y)).eventually <|
    ((t.sites.outletChart_diffeoOn j.2 j.1.prop (t.smoothTwists _ j.1.prop j.2)).smoothAt _ (boundary_subset_attachingCircle d)).continuousAt.eventually
      (o.mem_nhds (p (t.sites.outletChart_maps j.2 j.1.prop (boundary_subset_attachingCircle d))))

 filter_upwards[(continuousAt_fst (p := (x, y))).eventually u, continuousAt_snd.eventually v] with z h k l s q
 have w := r.injOn h k q
 unfold a b at w
 rw[t.sites.outletChart_base, t.sites.outletChart_base] at w
 have e' := (TorusFactor.signedDistance_eq i.2 e).mp <| Complex.ofReal_injective <|
    (Prod.mk.inj w).2
 linarith

lemma OppositeCollars.transfer_boundaryModel (a : OppositeCollars g h)
    (b : HasBoundaryModel g h.support)
   {B : Set ℂ}
   (m : BoundaryModel h W B) (k : B ⊆ closedUnitDisk) (c : IsClosed W)
   (d : g.support ∩ W ⊆ h.support) :
   HasBoundaryModel g W := by
 intro x i
 by_cases t : diskMap g.chart x ∈ W
 case neg => exact ((g.tend i).eventually (c.isOpen_compl.mem_nhds t)).mono fun _ u _ => u
 obtain ⟨⟨y, z⟩, u, v⟩ := d ⟨g.base_rim i, t⟩
 obtain ⟨j, rfl⟩ := show y ∈ unitCircleSet ∧ z = 0 from (zeroSlice_unitCircleSet.symm ▸ u : (y, z) ∈ zeroSlice unitCircleSet)
 have l := a _ i _ j
 rw[nhds_prod_eq] at l
 obtain ⟨P, p, Q, q, r⟩ := Filter.mem_prod_iff.mp l
 have hq := h.diffeoOn.localDiffeoAt _ u|>.image_mem_nhds
    (Filter.inter_mem (m _ u) (continuousAt_fst.eventually (p := fun z => z ∈ Q) q))
 rw[v] at hq
 filter_upwards[b _ i, p, (g.tend i).eventually hq] with w e f h' s k'
 obtain ⟨⟨z, y⟩, ⟨j, f'⟩, v⟩ := h'
 obtain ⟨m, rfl⟩ := j.mp (v.symm ▸ k')
 rcases (mem_closedBall_zero_iff.mp (k m)).eq_or_lt with eq|lt
 · exact e s ⟨_, boundary_subset_attachingCircle <| by simpa [unitCircleSet, mem_sphere] using eq, v⟩
 exact (@r (w, z) ⟨f, f'⟩) s lt v.symm

lemma BoundaryModel.add (a : BoundaryModel g W B) (c : IsClosed U) (d : Disjoint g.support U) :
   BoundaryModel g (W ∪ U) B := a.coincide fun _ i =>
  (show ∀ᶠx in _, x∉U from c.isOpen_compl.mem_nhds (disjoint_left.mp d i)).mono
    fun _ h => or_iff_left h

namespace TowerStage
variable {m : StageType} (r : TowerStage m)
lemma boundaryModel : BoundaryModel r.surface.attachingBoundary r.support closedUnitDisk := by
 by_cases e : m =.partiallyCapped
 swap
 · rw[r.support_of_single_sheet e]; exact r.surface.boundaryModel
 rw[r.support_eq_caps_union e]
 apply r.surface.boundaryModel.add (r.surface.sites.finite.isCompact_biUnion fun p _ => (r.cap p).isCompact_image).isClosed
 exact disjoint_right.mpr fun x u =>
   (r.interiorSupport_eq ▸ (iUnion₂_subset (fun p => r.caps e (p := p)) u) : x ∈ r.support\_).2

lemma face {i j : r.Outlet} (n : i ≠ j) : OppositeCollars (r.outletCircle i)
    (r.outletCircle j) := r.surface.face (mt Subtype.ext n)

lemma hasBoundaryModel (i : r.Outlet) : HasBoundaryModel (r.outletCircle i) r.support := by
 by_cases e : m =.partiallyCapped
 swap
 · rw[r.support_of_single_sheet e]; exact r.surface.hasBoundaryModel _
 rw[r.support_eq_caps_union e, biUnion_eq_iUnion]
 apply (r.surface.hasBoundaryModel _).union
 refine HasBoundaryModel.iUnion ?_
 intro p
 have n : i.val ≠ (p,.first) := by rintro h; have k := i.prop; simp [h, e, IsFreeFactor] at k
 have l := (r.surface.face n).congrNear (g' := r.outletCircle i) .refl (r.boundaryMatches e p)
 refine l.transfer_boundaryModel ((r.surface.hasBoundaryModel i.val).mono ((r.caps_attach e p.prop).trans sdiff_subset))
     (r.cap p).boundaryModel Subset.rfl (r.cap p).isCompact_image.isClosed ?_
 exact (r.contact e p.prop ▸ inter_subset_inter (r.surface.outgoingBoundary_subset_interior i.val |>.trans sdiff_subset) Subset.rfl)
end TowerStage

namespace Tower

-- type of front edge
def boundaryDomain : Tower → Set ℂ
| .terminal _ => unitCircleSet
| .attach .. => closedUnitDisk

lemma boundaryDomain_sub (x : Tower) : x.boundaryDomain ⊆ closedUnitDisk := by
  cases x
  · exact sphere_subset_closedBall
  exact .rfl

namespace Admissible
variable {x : Tower}

lemma boundaryModel (h : x.Admissible) :
    BoundaryModel x.attachingBoundary x.support x.boundaryDomain := by
 cases x with
 | terminal g => exact g.boundaryModel
 | attach r a =>
   exact r.boundaryModel.add
    (isCompact_iUnion fun i => (a i).compact_support).isClosed
    (disjoint_iUnion_right.mpr fun i => (h.internal i).symm)

lemma collapse (h : x.Admissible) (i : x.Terminal) :
    x.support = x.attachingBoundary.support ∧ x.terminalBoundary i = x.attachingBoundary ∨ (x.terminalBoundary i).support ⊆ x.interiorSupport := by
 cases x with
 | terminal g => exact Or.inl ⟨rfl, rfl⟩
 | attach => exact Or.inr (h.prior _)

variable {m : StageType} {r : TowerStage m} {a : r.Outlet → Tower} {i j : r.Outlet}
lemma there (h : (attach r a).Admissible) (n : i ≠ j) :
   OppositeCollars (a i).attachingBoundary (a j).attachingBoundary := (r.face n).congrNear (h.entry i) (h.entry j)

lemma face (h : x.Admissible) : Pairwise
    (fun i j => OppositeCollars (x.terminalBoundary i) (x.terminalBoundary j)) := by
 induction x with
 | terminal g =>
   intro ⟨⟩ ⟨⟩ n; exact (n rfl).elim
 | @attach m r a H =>
   intro ⟨i, l⟩ ⟨j, k⟩ n
   change OppositeCollars ((a i).terminalBoundary l) ((a j).terminalBoundary k)

   by_cases d : i = j
   · subst j
     exact H i (h.sub i) (mt (congrArg _) n)

   rcases (h.sub i).collapse l with l'|l'
   swap;· exact .disj ((h.sibling_interior_disjoint d).mono l' ((a j).outlet_subset k))
   rcases (h.sub j).collapse k with k'|k'
   swap;· exact .disj ((h.sibling_interior_disjoint (Ne.symm d)).symm.mono ((a i).outlet_subset l) k')
   rw[l'.2, k'.2]
   exact h.there d

lemma hasBoundaryModel (h : x.Admissible) (i : x.Terminal) : HasBoundaryModel
    (x.terminalBoundary i) x.support := by
 induction x with
 | terminal g => exact g.hasBoundaryModel
 | attach r a H =>
   obtain ⟨i, k⟩ := i
   change HasBoundaryModel ((a i).terminalBoundary k) (_ ∪ _)
   have b : HasBoundaryModel (a i).attachingBoundary r.support := (r.hasBoundaryModel i).congrNear (h.entry i)
   refine HasBoundaryModel.union ?_ (HasBoundaryModel.iUnion ?_)
   · rcases (h.sub i).collapse k with t|t
     · rwa[t.2]
     exact HasBoundaryModel.disj r.compact_support.isClosed ((h.interior_disjoint i).mono_left t)
   intro j
   by_cases n : i = j
   · subst j; exact H i (h.sub i) k

   rcases (h.sub i).collapse k with t|t
   swap
   · exact .disj (a j).compact_support.isClosed ((h.sibling_interior_disjoint n).mono_left t)
   rw[t.2]

   refine (h.there n).transfer_boundaryModel (b.mono ((h.entry_interiorSupport j).trans r.nostrict))
      (h.sub j).boundaryModel (boundaryDomain_sub _) (a j).compact_support.isClosed ?_
   rw[←h.contact j]
   exact inter_subset_inter ((h.entry_interiorSupport i).trans r.nostrict) Subset.rfl
end Admissible
end Tower

end DifferentialTopology.Handles

end

end

end OAI
