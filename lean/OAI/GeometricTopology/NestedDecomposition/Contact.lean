module

public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ZMultiples
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.UrysohnsLemma
public import OAI.GeometricTopology.Shrinking.Diagram

namespace OAI

@[expose] public section

/-!
A circle-valued map detects when the image of a complementary region in the decomposition
space is a single point.
-/
namespace GeometricTopology.NestedDecomposition

open Set Function Topology TopologicalSpace Filter Metric
set_option autoImplicit false
noncomputable section

section Test
variable {Y Z : Type*} [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
    [SimplyConnectedSpace Y] [NormalSpace Y]
    [MetricSpace Z] {K A : Set Y} {f : Y → Z} {x y : Y}

/-- The map is constant on the points of the closed set approached by one connected part of the complement. -/
theorem front_const (p : IsPreconnected K) (k : IsClosed K) (h : ContinuousOn f K)
    (q : (f '' frontier K).Countable) (c : IsPreconnected A) (b : A ⊆ Kᶜ)
    (l : x ∈ closure A) (r : y ∈ closure A) (hx : x ∈ K) (hy : y ∈ K) : f x = f y := by
  classical
  by_contra e
  let d (u : Y) := dist (f u) (f x)
  have C : (d '' frontier K).Countable := by
    change Set.Countable (((fun u : Z => dist u (f x)) ∘ f) '' frontier K)
    rw [image_comp]; exact q.image _
  have E : frontier K = K ∩ closure Kᶜ := by rw [frontier_eq_closure_inter_closure, k.closure_eq]
  have X : x ∈ frontier K := E.symm ▸ (show x ∈ K ∩ closure Kᶜ from ⟨hx, closure_mono b l⟩)
  have Y1 : y ∈ frontier K := E.symm ▸ (show y ∈ K ∩ closure Kᶜ from ⟨hy, closure_mono b r⟩)
  obtain ⟨a, v, m⟩ := (Set.Countable.dense_compl ℝ C).inter_open_nonempty
    (Ioo 0 (d y)) isOpen_Ioo (nonempty_Ioo.mpr (dist_pos.mpr (Ne.symm e)))
  let L := frontier K ∩ d ⁻¹' Iic a
  let R := frontier K ∩ d ⁻¹' Ici a
  have H : ContinuousOn d (frontier K) := ((continuous_id.dist (continuous_const (y := f x))).comp_continuousOn (h.mono k.frontier_subset))
  obtain ⟨g,G,G',-⟩ := exists_continuous_zero_one_of_isClosed (s:=L) (t:=R)
    (H.preimage_isClosed_of_isClosed isClosed_frontier isClosed_Iic)
    (H.preimage_isClosed_of_isClosed isClosed_frontier isClosed_Ici)
    (disjoint_left.mpr fun z hz h => m ⟨z, h.1, le_antisymm hz.2 h.2⟩)
  let t := ((↑) : ℝ → AddCircle (1 : ℝ)); have P : IsCoveringMap t := AddCircle.isCoveringMap_coe _
  have u (z : Y) (h : z ∈ frontier K) : t (g z) = 0 := by
    rcases le_total (d z) a with i|i
    · rw [show g z = 0 from G ⟨h, i⟩]; rfl
    rw [show g z = 1 from G' ⟨h, i⟩]; exact AddCircle.coe_period _
  let β := K.piecewise (fun _ => 0) (t ∘ g)
  have T (x) (hx : x ∈ K) : β x = 0 := piecewise_eq_of_mem _ _ _ hx
  have w (z : Y) (hz : z ∈ closure Kᶜ) : β z = t (g z) := by
    by_cases b : z ∈ K
    · exact (T _ b).trans (u z (E.symm ▸ (show z ∈ K ∩ closure Kᶜ from ⟨b, hz⟩))).symm
    simp [β, b]
  have a0 : Continuous β := Continuous.piecewise ?_ continuous_const (P.continuous.comp g.continuous)
  · obtain ⟨F, ⟨W, U⟩,-⟩ := P.existsUnique_continuousMap_lifts ⟨β, a0⟩ x 0 (by exact (T x hx).symm)
    have j (x) : t (F x) = β x := congrFun U x
    have D : EqOn ⇑F (fun _ => 0) K := P.eqOn_of_comp_eqOn p F.continuous.continuousOn
      continuousOn_const (fun z h => (j z).trans (T z h)) hx W
    have L' : EqOn ⇑F ⇑g (closure A) := P.eqOn_of_comp_eqOn c.closure F.continuous.continuousOn g.continuous.continuousOn
      (fun z h => (j z).trans (w _ (closure_mono b h))) l (W.trans (G (show x ∈ L from
        ⟨X, show d x ≤ a from by unfold d; rw [dist_self]; exact v.1.le⟩)).symm)
    exact zero_ne_one (((D hy).symm.trans (L' r)).trans (G' (show y ∈ R from ⟨Y1, v.2.le⟩)))
  exact fun z e => (u z e).symm
end Test

section Touch
variable {Y : Type*} [TopologicalSpace Y] [LocallyConnectedSpace Y]
    {K V A : Set Y} {x y : Y}

/-- Closure contact with a region's component. -/
theorem mem_connectedComponent (p : IsOpen V) (e : x ∈ closure (connectedComponentIn V y))
    (v : x ∈ V) :
    x ∈ connectedComponentIn V y := by
  let U := connectedComponentIn V x
  obtain ⟨z, t, u⟩ := mem_closure_iff_nhds.mp e U (p.connectedComponentIn.mem_nhds (mem_connectedComponentIn v))
  rw [connectedComponentIn_eq u, ← connectedComponentIn_eq (show z ∈ connectedComponentIn V x from t)]
  exact mem_connectedComponentIn v

/-- Reach a frontier from a point in the unknown region via an arbitrary connected tester. -/
theorem exists_accessible_point (k : IsClosed K) (q : IsPreconnected A) (h : x ∈ A) (a : x ∉ K)
    (s : (A ∩ K).Nonempty) :
    ∃ y ∈ A, y ∈ closure (connectedComponentIn Kᶜ x) ∧ y ∈ K := by
  by_contra c
  push Not at c
  let V := connectedComponentIn Kᶜ x
  have d : A ⊆ V := q.subset_of_closure_inter_subset k.isOpen_compl.connectedComponentIn
    ⟨x, h, mem_connectedComponentIn a⟩ (fun y i => mem_connectedComponent k.isOpen_compl i.1 (c y i.2 i.1))
  obtain ⟨y, i, j⟩ := s
  exact connectedComponentIn_subset Kᶜ x (d i) j
end Touch

end
end GeometricTopology.NestedDecomposition

end

end OAI
