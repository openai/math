module

public import OAI.GeometricTopology.BallPair.Basic
public import Mathlib.Topology.GDelta.Basic

namespace OAI

@[expose] public section

/-!
# A relative shrinking program: set up the ball-to-ball theorem

Another component of the disk embedding proof. This part is a formalization of one of the
key arguments in Freedman's blind-fold shrinking (cf. L. Siebenmann's account, section 5;
we'll use a version for **null** decompositions of **compact balls**, rel a specified closed
subset missing all singular values).

Can't, for example, assume a priori the inverse image of a small disk containing a bad point
is a disk, even when that would enable removing the biggest element in one approximation. In
this argument we'll make the vertical lines of a closed **relation** short. That will involve
exact replication of *a whole decomposition*, not trying to classify its elements. The invariant
(afterwards also apply in the horizontal direction) is based on working over a common coordinator
ball. One simplification is that we can maintain level equality over the *whole* coordinator
ball (also over the prepared region).
-/
namespace GeometricTopology.Shrinking

open Set Function Topology TopologicalSpace Filter Metric

set_option autoImplicit false
-- All spaces used here have compatible metrics.
noncomputable section

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  {f : X → Z} {g : Y → Z} {bX : Set X} {bY : Set Y} {bZ : Set Z} {x w : X} {y : Y}

/-- Metric detections of size. `ε` will always be positive. -/
def largeFibers (f : X → Z) (ε : ℝ) := {z | ∃ x y, f x = z ∧ f y = z ∧ ε ≤ dist x y}

def nonsingletonFibers (f : X → Z) := {z | ∃ x y, f x = z ∧ f y = z ∧ x ≠ y}

def HasNullFibers (f : X → Z) := ∀ ε > 0, (largeFibers f ε).Finite

omit [MetricSpace Z] in
lemma big_sub {ε : ℝ} (h : 0 < ε) : largeFibers f ε ⊆ nonsingletonFibers f := by
  rintro z ⟨x, y, a, b, v⟩
  exact ⟨x, y, a, b, dist_pos.mp (h.trans_le v)⟩

omit [MetricSpace Z] in
theorem HasNullFibers.countable (p : HasNullFibers f) : (nonsingletonFibers f).Countable := by
  refine Set.Countable.mono ?_ (countable_iUnion (fun n : ℕ => (p (1 / (n+1)) (by positivity)).countable))
  rintro z ⟨x, y, a, b, e⟩
  obtain ⟨n, h⟩ := exists_nat_one_div_lt (dist_pos.mpr e)
  exact mem_iUnion.mpr ⟨n, x, y, a, b, h.le⟩

/-- One of the two functions from the balls to the coordinator ball. -/
structure QuotientWithNullFibers (bX : Set X) (bZ : Set Z) where
  q : X → Z
  surj : Surjective q
  cont : Continuous q
  boundary_preimage : q ⁻¹' bZ = bX
  boundary_singleton : Disjoint bZ (nonsingletonFibers q)
  null_fibers : HasNullFibers q
  nowhereDense : IsNowhereDense (nonsingletonFibers q)

structure QuotientComparison (bX : Set X) (bY : Set Y) (bZ : Set Z) where
  left : QuotientWithNullFibers bX bZ
  right : QuotientWithNullFibers bY bZ
  fixedSet : Set Z
  inside : bZ ⊆ fixedSet
  fixed_closed : IsClosed fixedSet
  regular_frontier_left : Disjoint (frontier fixedSet) (nonsingletonFibers left.q)
  regular_frontier_right : Disjoint (frontier fixedSet) (nonsingletonFibers right.q)
  separateLeft (z : Z) : z ∉ fixedSet → z ∈ nonsingletonFibers left.q → z ∉ closure (nonsingletonFibers right.q)
  separateRight (z : Z) : z ∉ fixedSet → z ∈ nonsingletonFibers right.q → z ∉ closure (nonsingletonFibers left.q)
  fixedGraph : CompactGraph (left.q ⁻¹' fixedSet) (right.q ⁻¹' fixedSet)
  commutes (x : X) (y : Y) : fixedGraph.rel x y → left.q x = right.q y

variable (p : QuotientComparison bX bY bZ)

namespace QuotientComparison

def corresponds (x : X) (y : Y) :=
    p.fixedGraph.rel x y ∨ (p.left.q x ∉ p.fixedSet ∧ p.left.q x = p.right.q y)

abbrev graph := {z : X × Y | p.corresponds z.1 z.2}

def reverse : QuotientComparison bY bX bZ where
  left := p.right
  right := p.left
  fixedSet := p.fixedSet
  inside := p.inside
  fixed_closed := p.fixed_closed
  regular_frontier_left := p.regular_frontier_right
  regular_frontier_right := p.regular_frontier_left
  separateLeft := p.separateRight
  separateRight := p.separateLeft
  fixedGraph := p.fixedGraph.symm
  commutes _ _ h := (p.commutes _ _ h).symm

lemma rev {x y} : p.reverse.corresponds y x ↔ p.corresponds x y := by
  apply or_congr (show _ from Iff.rfl)
  exact ⟨fun ⟨h, u⟩ => ⟨u ▸ h, u.symm⟩, fun ⟨h, u⟩ => ⟨u ▸ h, u.symm⟩⟩

lemma quotient_eq {x y} (h : p.corresponds x y) : p.left.q x = p.right.q y :=
    h.elim (p.commutes x y) (·.2)

lemma mem_fixedGraph {x y} (h : p.corresponds x y) (k : p.left.q x ∈ p.fixedSet) :
    p.fixedGraph.rel x y :=
  h.resolve_right (fun t => t.1 k)

/-- Closedness (seam singleton requirement, not continuity of a hypothetical inverse). -/
theorem graph_closed : IsClosed p.graph := by
  let N : Set (X × Y) := {v | p.left.q v.1 = p.right.q v.2} ∩
    (p.left.q ∘ Prod.fst) ⁻¹' (interior p.fixedSet)ᶜ
  have h := isClosed_eq (p.left.cont.comp continuous_fst) (p.right.cont.comp continuous_snd)
  suffices k : p.graph = p.fixedGraph.graph ∪ N by
    rw [k]; exact p.fixedGraph.compact.isClosed.union (h.inter
      (isOpen_interior.isClosed_compl.preimage (p.left.cont.comp continuous_fst)))
  ext ⟨x, y⟩
  constructor
  · rintro (a|⟨b, e⟩); exact Or.inl a; exact Or.inr ⟨e, fun h => b (interior_subset h)⟩
  rintro (f|⟨d, k⟩); exact Or.inl f
  by_cases h : p.left.q x ∈ p.fixedSet
  · obtain ⟨w, a⟩ := p.fixedGraph.source_iff.mpr h
    rcases eq_or_ne y w with rfl|e; exact Or.inl a
    exact False.elim (disjoint_left.mp p.regular_frontier_right (show p.left.q x ∈ frontier p.fixedSet from ⟨subset_closure h, k⟩)
      ⟨y, w, Eq.symm (show p.left.q x = _ from d), (p.commutes x w a).symm, e⟩)
  exact Or.inr ⟨h, d⟩

lemma surjective_left (x : X) : ∃ y, p.corresponds x y := by
  by_cases h : p.left.q x ∈ p.fixedSet
  · exact (p.fixedGraph.source_iff.mpr h).imp (fun _ => Or.inl)
  obtain ⟨y, v⟩ := p.right.surj (p.left.q x)
  exact ⟨y, Or.inr ⟨h, v.symm⟩⟩

lemma surjective_right (y : Y) : ∃ x, p.corresponds x y :=
    (p.reverse.surjective_left y).imp (fun _ => p.rev.mp)

lemma fiber_diameter_bound {ε : ℝ} (h : largeFibers p.left.q ε ⊆ p.fixedSet) (k : 0 < ε) :
    ∀ x w y, p.corresponds x y → p.corresponds w y → dist x w < ε := by
  intro x u y b a
  by_cases k : p.right.q y ∈ p.fixedSet
  · rwa [p.fixedGraph.unique_left (p.mem_fixedGraph b ((p.quotient_eq b).symm ▸ k)) (p.mem_fixedGraph a ((p.quotient_eq a).symm ▸ k)), dist_self]
  exact lt_of_not_ge (fun t => k (h ⟨x, u, p.quotient_eq b, p.quotient_eq a, t⟩))

end QuotientComparison

end
end GeometricTopology.Shrinking

end

end OAI
