module

public import OAI.DifferentialTopology.Handles.RegularDisks

/-! Access to the regular locus from the collars in a tower family. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma BoundaryModel.euclideanSphere
  {g : FramedCircle} {N : Set complexTwoSpace} {L : Set ℂ} {t : unitCircle}
  (m : BoundaryModel g N L)
  (l:∃ᶠr in 𝓝 (1:ℝ), r≠1 ∧ r • t.val ∈ L):
    ∃ᶠy in 𝓝 (g.circle t),y∈N\g.support:=by
 let f (r : ℝ) : complexTwoSpace := (r • t.val, 0)
 have h : f 1 = circleInPlane t := by simp[f, circleInPlane]
 have i : f 1 ∈ attachingCircle := h ▸ circleInPlane_attachingCircle _
 have c : ContinuousAt f 1 := by unfold f; fun_prop
 rw[FramedCircle.circle, comp_apply,←h]
 apply ((g.diffeoOn.smoothAt _ i).continuousAt.comp c).frequently
 refine (l.and_eventually ((eventually_gt_nhds (show 0<(1 : ℝ) from one_pos)).and <|
    c.eventually ((m _ i).and (g.boundaryModel _ i)))).mono ?_
 intro x r
 refine ⟨r.2.2.1.mpr ⟨r.1.2, rfl⟩, fun d => r.1.1 ?_⟩
 have j := mem_unitCircleSet.mp (r.2.2.2.mp d).1
 rw [show (f x).1 = x • t.val from rfl, norm_smul, unitSphere.unit, mul_one, Real.norm_of_nonneg r.2.1.le] at j
 exact j

lemma Collar.outer {V}(s:Collar V)(t:unitCircle):∃ᶠy in 𝓝
    (s.boundary.circle t), y∈s.interiorSupport:= by
 have j:∃ᶠr in 𝓝 (1:ℝ), r∈Ioi 1:= frequently_mem_iff_neBot.mpr
     (show (𝓝[>] (1 : ℝ)).NeBot from inferInstance)
 exact s.boundaryModel.euclideanSphere (j.mono fun r p =>
    ⟨(mem_Ioi.mp p).ne', show 1 ≤ ‖r • t.val‖ from by
       rw[norm_smul, unitSphere.unit, mul_one, Real.norm_of_nonneg (one_pos.trans (mem_Ioi.mp p)).le]
       exact (mem_Ioi.mp p).le⟩)

lemma BoundaryModel.inside {N} {g : FramedCircle} (m : BoundaryModel g N closedUnitDisk)
    (t : unitCircle) :
     ∃ᶠy in 𝓝 (g.circle t), y∈N\g.support:=by
 have j:∃ᶠr in 𝓝 (1:ℝ), r∈Iio 1:= frequently_mem_iff_neBot.mpr
     (show (𝓝[<] (1 : ℝ)).NeBot from inferInstance)
 exact m.euclideanSphere ((j.and_eventually (eventually_gt_nhds one_pos)).mono fun r p =>
    ⟨(mem_Iio.mp p.1).ne, mem_closedUnitDisk_iff.mpr (by
       rw[norm_smul, unitSphere.unit, mul_one, Real.norm_of_nonneg p.2.le]
       exact (mem_Iio.mp p.1).le)⟩)

namespace TowerFamily
variable {V N P B : Set complexTwoSpace} {I : Type} {G : TowerFamily I V}

/-- The abstract propagation property. -/
structure CapCondition (G : TowerFamily I V) (N : Set complexTwoSpace) : Prop where
  collarAgreement :∀ i, AgreeNear (G i).collar.interiorSupport (G i).collar.support N
  propagates :∀ {P}, PropagatesOnSheets N P → (∀ i, (P ∩ (G i).collar.interiorSupport).Nonempty) → CountablyParametrized 1 (N\P)

lemma CapCondition.collar_subset_regularLocus (b : CapCondition G N) (i : I) : (G i).collar.interiorSupport ⊆ regularLocus N := fun x m =>
  ((G i).collar.regularInterior x m).congrNear (b.collarAgreement i x m)
lemma CapCondition.area (b : CapCondition G N) (i : I) :
   AgreeNear (G i).collar.interiorSupport (G i).collar.interiorSupport N := fun x m => by
  filter_upwards[b.collarAgreement i x m, (G i).collar.boundary.isCompact_image.isClosed.isOpen_compl.mem_nhds m.2] with y u t
  exact u.trans (and_iff_left t).symm
lemma CapCondition.reach (b : CapCondition G N) (u : PropagatesOnSheets N P)
   (h :∀ i, (P ∩ (G i).collar.interiorSupport).Nonempty) : P = Handles.regularLocus N :=
  u.full (b.propagates u h)

namespace PropagationData
variable [Finite I] {K : I → Set complexTwoSpace} (b : G.PropagationData N K B) (i : I)
include b

def collaredPiece (G : TowerFamily I V) (K : I → Set complexTwoSpace) (i : I) :=
    (G i).collar.support ∪ K i

omit [Finite I] in lemma part : collaredPiece G K i ⊆ N := b.union_eq.symm ▸ subset_iUnion (collaredPiece G K) i
omit [Finite I] in lemma site : collaredPiece G K i ⊆ V := union_subset (G i).collar.subset (b.contained _)
omit [Finite I] in lemma proper : IsOpen (V\collaredPiece G K i) := by
 rw[collaredPiece,←sdiff_sdiff]
 exact (G i).collar.openComplement.sdiff (b.pieces _).compact.isClosed
omit [Finite I] in lemma meets' {j : I} (n : i ≠ j) :
   collaredPiece G K i ∩ collaredPiece G K j ⊆ B := by
  rintro x ⟨(p|p), (t|t)⟩
  · exact (disjoint_left.mp (b.disjoint n) ((G i).collarAgreement p) ((G j).collarAgreement t)).elim
  · exact (n (b.overlapsCollar i j ⟨p, t⟩).1).elim
  · exact (n (b.overlapsCollar j i ⟨t, p⟩).1.symm).elim
  exact b.pairwiseOverlap n ⟨p, t⟩

lemma sheet :
   AgreeNear (collaredPiece G K i\B) (collaredPiece G K i) N := by
  intro x h
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr fun n : i ≠ j =>
      (show ∀ᶠy in 𝓝 x, y∈V\collaredPiece G K j from (b.proper _).mem_nhds
        ⟨b.site _ h.1, fun d => h.2 (b.meets' _ n ⟨h.1, d⟩)⟩)] with y q
  refine ⟨?_, fun m => b.part i m⟩
  intro m
  rw [b.union_eq] at m
  obtain ⟨j, w⟩ := mem_iUnion.mp m
  exact (not_not.mp fun n => (q j n).2 w) ▸ w

lemma edge(x)(a:x∈(G i).collar.support):∀ᶠy in 𝓝 x,y∈N↔y∈(G i).collar.support∪K i:=
  b.sheet _ _ ⟨Or.inl a, disjoint_left.mp (b.avoids _) a⟩

lemma collarAgreement :
   AgreeNear (G i).collar.interiorSupport (G i).collar.support N := by
 intro x h
 have e:∀ᶠy in 𝓝 x,y∉K i:= (b.pieces i).compact.isClosed.isOpen_compl.mem_nhds
    (fun d => h.2 (b.overlapsCollar i i ⟨h.1, d⟩).2)
 filter_upwards[b.edge i x h.1, e] with y u v
 exact u.trans (or_iff_left v)

lemma interiorAgreement :
   AgreeNear (K i\((G i).collar.boundary.support ∪ B)) (K i) N := by
 intro x h
 filter_upwards[b.sheet i x ⟨Or.inr h.1, mt Or.inr h.2⟩, (G i).collar.openComplement.mem_nhds ⟨b.contained _ h.1,
    fun d => h.2 (Or.inl (b.overlapsCollar i i ⟨d, h.1⟩).2)⟩] with y u v
 exact u.trans (or_iff_right v.2)

lemma seam (m : BoundaryModel (G i).collar.boundary (K i) closedUnitDisk) (t : unitCircle) :
     RegularSheetPoint N ((G i).collar.boundary.circle t) := by
 let s := (G i).collar
 have e := b.edge i _ (s.containsBoundary (s.boundary.circle_mem_image t))
 have p := circleInPlane_attachingCircle t
 refine ⟨s.boundary.chart, circleInPlane t, rfl, s.boundary.diffeoOn.localDiffeoAt _ p, rfl,?_⟩
 filter_upwards[(s.boundary.diffeoOn.smoothAt _ p).continuousAt.eventually e, m _ p, s.boundaryModel _ p] with y h u v
 rw[h, mem_union, u, v]
 refine ⟨fun a => a.elim (fun t => t.2) (fun t => t.2), fun a =>?_⟩
 exact (le_total 1 ‖y.1‖).imp (fun z => ⟨z, a⟩) (fun z => ⟨mem_closedUnitDisk_iff.mpr z, a⟩)

lemma access (m : BoundaryModel (G i).collar.boundary (K i) closedUnitDisk)
   (u : PropagatesOnSheets N P) (a : (G i).collar.interiorSupport ⊆ P) :
    AccessibleFrom (G i).collar.boundary.support (K i\(G i).collar.boundary.support) P := by
 let s := (G i).collar
 have x := b.seam i m 1
 have e:∀ᶠy in 𝓝 (s.boundary.circle 1), y∈N→(s.boundary.circle 1∈P ↔ y∈P):=
    (u.locallyConstant _ x).mp (x.eventually_regular.mono fun _ d l h => l (d h))
 obtain ⟨w, y, z⟩ := ((s.outer 1).and_eventually e).exists
 have j := (z (regularLocus_sub <| u.regular <| a y)).mpr (a y)
 exact ⟨_, s.boundary.circle_mem_image _, ((m.inside 1).and_eventually e).mono fun _ h =>
   ⟨h.1, (h.2 (b.part i <| Or.inr h.1.1)).mp j⟩⟩

lemma propagates : CapCondition G N := by
 refine ⟨b.collarAgreement, fun {P} u h =>?_⟩
 rw[b.union_eq, iUnion_sdiff]
 refine countablyParametrized_iUnion fun i =>?_
 have a := u.propagate_connected (G i).collar.connected (fun x m => ((G i).collar.regularInterior x m).congrNear
     (b.collarAgreement i _ m)) (h i)
 rw[union_sdiff_distrib]
 refine ((G i).collar.boundary.parametrizedDimension.subset (fun x m => not_not.mp fun n => m.2 (a ⟨m.1, n⟩))).union ?_
 rcases (b.pieces i).propagation with t|t
 · rw[t]; exact (G i).collar.boundary.parametrizedDimension.subset sdiff_subset
 exact t.2 _ _ (b.interiorAgreement i) u (b.access i t.1 u a)

end PropagationData

lemma PairwiseDisjoint.propagates [Finite I] (a : G.PairwiseDisjoint) :
    CapCondition G G.support := a.propagationCover.propagates
lemma TerminalDisks.propagates [Finite I] {d : G.Terminal → ambientSelfMap}
    (m : G.TerminalDisks d) : CapCondition G (G.cappedSupport d) := m.propagationCover.propagates

end TowerFamily

end DifferentialTopology.Handles

end

end

end OAI
