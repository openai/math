module

public import OAI.DifferentialTopology.Handles.TowerModel.SingleStage
public import OAI.GeometricTopology.TorusCompression.Iteration

/-!
Composition of compatible cuts increases depth while preserving a specified subset of the
ambient space.
-/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.TowerModel
open GeometricTopology (CircleHomeomorphism SquareBoundary CompactGraph Plane)
open GeometricTopology.TorusSubdivision
open GeometricTopology.TorusEmbedding (circleEquiv squareHomeomorph radialPoint TorusParametrization UnitCircle circleCoord polarPoint)
open GeometricTopology.TorusCompression (AdmitsAngularControl HasPlugs Cut attachingImage)
open GeometricTopology.TorusInsertion
open scoped ContDiff
open GeometricTopology.TorusCompression

variable {p q : TorusParametrization} {U X : Set complexTwoSpace}
abbrev modelCollar := GeometricTopology.TorusEmbedding.ReplacementSupport
lemma exists_plugs_of_depth_zero {I : Type}[Finite I] {p} {a : Cut p I} (g : IteratedCut 0 a) :
      ∃ C, a.Realizable C ∧ HasPlugs C := by
 obtain ⟨v, x, y,-⟩ := g.exists_small_child_tori (fun _ => (0 : ℝ)) 0 1 (fun _ _ _ _ => by simp) continuous_const.continuousOn one_pos
 exact ⟨_, x, y⟩

/-- Composition of compatible cuts with the required depth relation. -/
lemma iteratedCut_compose {I : Type}[Finite I] {J : I → Type}[∀ i, Finite (J i)] {a : Cut p I}
  {b : GeometricTopology.TorusCompression.ChildCuts (κ := J) a} (w : GeometricTopology.TorusCompression.CompatibleCuts a b) {n m}
  (k : (m = 0 ∧ n = 0 ∧∃ C, a.Realizable C) ∨ (m = n+1 ∧ AdmitsAngularControl a))
  (t :∀ i, IteratedCut n (b i)) :
   IteratedCut m (w.composeCuts a b) := by
 rcases k with ⟨rfl, rfl, C, h⟩|⟨rfl, h⟩
 · choose D U P using fun i => exists_plugs_of_depth_zero (t i)
   exact IteratedCut.done (GeometricTopology.TorusCompression.composeTori C D) (h.append w U)
     (fun ⟨i, k⟩ => Series.exists_plugTemplate C D i k (P i _))
 exact IteratedCut.shift a b w t h

/-- A realization of a tower at a prescribed depth covering the protected set. -/
structure StageRealization (p : TorusParametrization) (U X : Set complexTwoSpace) (n : ℕ) where
    Index : Type
    [finite : Finite Index]
    cut : Cut p Index
    depth : IteratedCut n cut
    exteriorSubset : cut.K\U ⊆ attachingImage p
    covers : X ⊆ cut.K
    disjointFromBoundary : Disjoint cut.boundary X
    neighborhoods : Index → Set complexTwoSpace
    admissible :∀ j, modelCollar cut.K U SupportsTower (cut.childEmbeddings j) (neighborhoods j)
    pairwiseDisjoint : Pairwise (Disjoint on neighborhoods)
    avoids :∀ j, Disjoint X (neighborhoods j)
    contained :∀ j, neighborhoods j ⊆ U
attribute [instance] StageRealization.finite

variable {n m : ℕ}

lemma StageRealization.restrict_protected (b : StageRealization p U X n) {V} (v : V ⊆ X) :
    Nonempty (StageRealization p U V n) :=
  ⟨{b with covers := v.trans b.covers, disjointFromBoundary := b.disjointFromBoundary.mono_right v, avoids := fun _ => (b.avoids _).mono_left v}⟩

lemma StageRealization.cut_subset (b : StageRealization p U X n) {V} (v : U ⊆ V)
    (r : attachingImage p ⊆ V) :
   b.cut.K ⊆ V := by
    intro x h
    by_cases k : x ∈ U
    · exact v k
    exact r (b.exteriorSubset ⟨h, k⟩)

lemma modelCollar.enlarge_collar {U V P K T : Set complexTwoSpace}
   (m : modelCollar K V SupportsTower q P)
   (z : P ⊆ V) (o : IsOpen V)
   (h : V ⊆ U) (f : T ∩ V ⊆ K) : modelCollar T U SupportsTower q P := by
 refine ⟨m.movable.mono h, fun S v u =>?_⟩
 obtain ⟨A, r, b, d⟩ := m.exists_embedding (S ∩ V) (v.inter o) (subset_inter u z)
 exact ⟨_, r.trans inter_subset_left, b,
    disjoint_left.mpr fun _ k w => disjoint_left.mp d k (f ⟨w, (r (interior_subset k)).2⟩)⟩

section Merge

variable {I : Type}[Finite I] {a : Cut p I}
variable {N Y : I → Set complexTwoSpace}
variable (b :∀ j, StageRealization (a.childEmbeddings j) (N j\a.K) (Y j) n)
abbrev extendedCut := GeometricTopology.TorusCompression.ChildCuts (κ := fun j => (b j).Index) a
abbrev cutFamily : extendedCut b := fun j => (b j).cut

structure CutNeighborhoods (a : Cut p I) (U : Set complexTwoSpace)
    (N : I → Set complexTwoSpace) : Prop where
    contained : ∀ i, N i ⊆ U
    containsAttachments : ∀ i, attachingImage (a.childEmbeddings i) ⊆ N i
    openSets : ∀ i, IsOpen (N i)
    disjoint : Pairwise (Disjoint on N)
variable (g : CutNeighborhoods a U N)
include g b
omit [Finite I] in
lemma childCut_subset (i) : (cutFamily b i).K ⊆ N i :=
    (b i).cut_subset sdiff_subset (g.containsAttachments _)

omit [Finite I] in
lemma compatibleCuts : GeometricTopology.TorusCompression.CompatibleCuts a (cutFamily b) :=
  ⟨fun j _ k => (b j).exteriorSubset ⟨k.2, fun e => e.2 k.1⟩,
  fun i j h => (g.disjoint h).mono (childCut_subset b g i) (childCut_subset b g j)⟩

theorem glue_realizations
  (u : X ⊆ a.K) (s : Disjoint a.boundary X)
  (r : a.K\U ⊆ attachingImage p)
  (k : (m = 0 ∧ n = 0 ∧∃ C, a.Realizable C) ∨ (m = n+1 ∧ AdmitsAngularControl a))
  (w :∀ i, attachingImage (a.childEmbeddings i) ∩ X ⊆ Y i)
  (v :∀ i, a.K ∩ Y i ⊆ X) :
   Nonempty (StageRealization p U (X ∪⋃i, Y i) m) := by
 let z := compatibleCuts b g
 let f := z.composeCuts a (cutFamily b)
 refine ⟨{
    Index := Σi, (b i).Index
    cut := f
    depth := iteratedCut_compose z k (fun i => (b i).depth)
    exteriorSubset :=?ar
    covers := union_subset_union u (iUnion_mono fun i => (b i).covers)
    disjointFromBoundary :=?shade
    neighborhoods := fun j => (b j.1).neighborhoods j.2
    admissible :=?firm
    pairwiseDisjoint :=?dis
    avoids :=?away
    contained := fun ⟨i, t⟩ => ((b i).contained t).trans (sdiff_subset.trans (g.contained i)) }⟩

 case ar =>
  rintro x ⟨(l|l), q⟩
  · exact r ⟨l, q⟩
  obtain ⟨i, t⟩ := mem_iUnion.mp l
  exact (q (g.contained i (childCut_subset b g _ t))).elim
 case shade =>
  rw[show f.boundary = a.boundary ∪⋃i, (b i).cut.boundary from rfl, disjoint_union_left, disjoint_union_right,
       disjoint_iUnion_right, disjoint_iUnion_left]
  refine ⟨⟨s, fun i => disjoint_left.mpr fun _ l y => disjoint_left.mp s l (v i ⟨a.boundary_subset l, y⟩)⟩,
        fun i =>?_⟩
  rw[disjoint_union_right, disjoint_iUnion_right]
  refine ⟨disjoint_left.mpr fun _ l y => disjoint_left.mp (b i).disjointFromBoundary l
        (w i ⟨z.fits _ ⟨u y, (b i).cut.boundary_subset l⟩, y⟩), fun j =>?_⟩
  by_cases d : i = j
  · subst j; exact (b i).disjointFromBoundary
  exact (z.top d).mono (b i).cut.boundary_subset (b j).covers
 case firm =>
  rintro ⟨i, t⟩
  refine modelCollar.enlarge_collar ((b i).admissible t) ((b i).contained _) ((g.openSets i).sdiff a.compact.isClosed)
      (sdiff_subset.trans (g.contained i)) ?_
  rintro x ⟨(l|l), h⟩
  · exact (h.2 l).elim
  obtain ⟨j, t⟩ := mem_iUnion.mp l
  by_cases d : i = j
  · subst j; exact t
  exact (disjoint_left.mp (g.disjoint d) h.1 (childCut_subset b g _ t)).elim
 case dis =>
  rintro ⟨i, t⟩ ⟨j, y⟩ n
  by_cases d : i = j
  · subst j
    exact (b i).pairwiseDisjoint (show t ≠ y from fun e => n (e ▸ rfl))
  exact (g.disjoint d).mono (((b i).contained t).trans sdiff_subset) (((b j).contained y).trans sdiff_subset)
 case away =>
  rintro ⟨i, t⟩
  rw [disjoint_union_left, disjoint_iUnion_left]
  refine ⟨disjoint_right.mpr fun _ j y => ((b i).contained t j).2 (u y), fun j =>?_⟩
  by_cases d : j = i
  · subst j; exact (b i).avoids t
  exact (g.disjoint d).mono ((b j).covers.trans (childCut_subset b g _)) (((b i).contained t).trans sdiff_subset)
end Merge

end DifferentialTopology.Handles.TowerModel

end

end

end OAI
