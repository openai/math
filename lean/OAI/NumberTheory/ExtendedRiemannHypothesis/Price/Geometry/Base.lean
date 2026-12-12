module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Axis
public import Mathlib.Analysis.Convex.KreinMilman

/-! # Centered polytopes

Instance and API patterns after Mathlib (notably Analysis/Convex/Body.lean,
Paul A. Reichert 2022, Apache 2.0).

A `Cell` is a plane polytope containing 0; ordered by inclusion.
`Cell.hull s` always includes zero; `Cell.vertices` is a canonical generating
set (all extreme points, not necessarily including zero).

Addition is Minkowski sum, supremum is convex hull of union,
and scalar multiplication (all real scalars) is scaling from 0.
Intersection will be provided separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise NNReal Classical

/-- A polytope in the plane containing the origin. -/
structure Cell where
  carrier : Set Plane
  zero_mem' : 0 ∈ carrier
  fg' : ∃ s : Finset Plane, convexHull ℝ (s : Set Plane) = carrier

namespace Cell

instance : SetLike Cell Plane where
  coe := carrier
  coe_injective K L h := by cases K; cases L; congr

instance : PartialOrder Cell := .ofSetLike _ _

variable (K L : Cell)

@[ext] lemma ext {K L : Cell} (h : ∀ x, x ∈ K ↔ x ∈ L) : K = L :=
  SetLike.ext h

@[simp] lemma zero_mem : 0 ∈ K := K.zero_mem'

lemma nonempty : (K : Set Plane).Nonempty := ⟨_, K.zero_mem⟩

lemma fg : ∃ s : Finset Plane, convexHull ℝ (s : Set Plane) = K := K.fg'

lemma convex : Convex ℝ (K : Set Plane) := by
  obtain ⟨_, h⟩ := K.fg
  exact h ▸ convex_convexHull ..

lemma isCompact : IsCompact (K : Set Plane) := by
  obtain ⟨s, h⟩ := K.fg
  exact h ▸ s.finite_toSet.isCompact_convexHull ℝ

lemma isClosed : IsClosed (K : Set Plane) := K.isCompact.isClosed

/-! ### Vertices -/

lemma finite_extremePoints : ((K : Set Plane).extremePoints ℝ).Finite := by
  obtain ⟨s, h⟩ := K.fg
  rw [← h]
  exact s.finite_toSet.subset extremePoints_convexHull_subset

/-- Extreme points as a finite set. -/
def vertices : Finset Plane := K.finite_extremePoints.toFinset

lemma coe_vertices : (K.vertices : Set Plane) = (K : Set Plane).extremePoints ℝ :=
  Set.Finite.coe_toFinset _

lemma vertices_subset : (K.vertices : Set Plane) ⊆ K := by
  rw [K.coe_vertices]
  exact extremePoints_subset

lemma convexHull_vertices : convexHull ℝ (K.vertices : Set Plane) = K := by
  rw [K.coe_vertices, ← (K.finite_extremePoints.isClosed_convexHull ℝ).closure_eq]
  exact closure_convexHull_extremePoints K.isCompact K.convex

lemma vertices_nonempty : K.vertices.Nonempty := by
  rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), K.convexHull_vertices]
  exact K.nonempty

lemma vertices_min {s : Finset Plane} (h : convexHull ℝ (s : Set Plane) = K) :
    K.vertices ⊆ s := by
  rw [← Finset.coe_subset, K.coe_vertices, ← h]
  exact extremePoints_convexHull_subset

lemma vertices_subset_iff {S : Set Plane} (hS : Convex ℝ S) :
    (K.vertices : Set Plane) ⊆ S ↔ (K : Set Plane) ⊆ S :=
  ⟨fun h => K.convexHull_vertices ▸ convexHull_min h hS, K.vertices_subset.trans⟩

/-! ### Radius -/

/-- Maximum norm on the cell; computed via vertices. -/
def radius : ℝ := K.vertices.sup' K.vertices_nonempty (‖·‖)

lemma radius_le {R : ℝ} : K.radius ≤ R ↔ ∀ x ∈ K, ‖x‖ ≤ R := by
  simpa [radius, Finset.sup'_le_iff, Set.subset_def, Metric.mem_closedBall] using
    K.vertices_subset_iff (convex_closedBall (0 : Plane) R)

lemma norm_le_radius {x : Plane} (hx : x ∈ K) : ‖x‖ ≤ K.radius := K.radius_le.mp le_rfl _ hx

lemma radius_mono : Monotone radius :=
  fun _ L h => (radius_le _).mpr fun _ hx => L.norm_le_radius (h hx)

lemma radius_nonneg : 0 ≤ K.radius := by simpa using K.norm_le_radius K.zero_mem

/-! ### Supremum and bottom -/

instance : Zero Cell := ⟨⟨{0}, rfl, {0}, by simp⟩⟩

@[simp] lemma coe_zero : ((0 : Cell) : Set Plane) = {0} := rfl

@[simp] lemma mem_zero {x : Plane} : x ∈ (0 : Cell) ↔ x = 0 := Iff.rfl

lemma zero_le : 0 ≤ K := Set.singleton_subset_iff.mpr K.zero_mem

instance : OrderBot Cell where
  bot := 0
  bot_le := zero_le

instance : Inhabited Cell := ⟨0⟩

@[simp] lemma bot_eq_zero : (⊥ : Cell) = 0 := rfl

@[simp] lemma radius_zero : radius 0 = 0 :=
  le_antisymm (by simp [radius_le]) (radius_nonneg _)

lemma merge_vertices :
    convexHull ℝ ((K.vertices ∪ L.vertices : Finset Plane) : Set Plane) =
      convexHull ℝ ((K : Set Plane) ∪ L) := by
  rw [Finset.coe_union]
  conv_rhs => rw [← K.convexHull_vertices, ← L.convexHull_vertices]
  exact ((convexHull ℝ).closure_sup_closure ..).symm

instance : SemilatticeSup Cell where
  sup K L := {
    carrier := convexHull ℝ ((K : Set Plane) ∪ L)
    zero_mem' := subset_convexHull _ _ (Or.inl K.zero_mem)
    fg' := ⟨_, merge_vertices K L⟩
  }
  le_sup_left _ _ _ h := subset_convexHull _ _ (Or.inl h)
  le_sup_right _ _ _ h := subset_convexHull _ _ (Or.inr h)
  sup_le _ _ M h h' := convexHull_min (Set.union_subset h h') M.convex

lemma coe_sup : ((K ⊔ L : Cell) : Set Plane) = convexHull ℝ ((K : Set Plane) ∪ L) := rfl

lemma radius_sup : (K ⊔ L).radius = max K.radius L.radius := by
  refine le_antisymm ?_ (max_le (radius_mono le_sup_left) (radius_mono le_sup_right))
  rw [radius_le]
  simp only [← mem_closedBall_zero_iff, ← SetLike.mem_coe, ← Set.subset_def, coe_sup]
  refine convexHull_min (Set.union_subset ?_ ?_) (convex_closedBall ..)
  · exact fun _ hx => mem_closedBall_zero_iff.mpr ((K.norm_le_radius hx).trans (le_max_left ..))
  · exact fun _ hx => mem_closedBall_zero_iff.mpr ((L.norm_le_radius hx).trans (le_max_right ..))

lemma vertices_sup_subset : (K ⊔ L).vertices ⊆ K.vertices ∪ L.vertices :=
  vertices_min _ (merge_vertices K L)

/-! ### Cells generated by finite sets -/

/-- The cell generated by a finite set. Always includes zero. -/
def hull (s : Finset Plane) : Cell where
  carrier := convexHull ℝ (insert 0 (s : Set Plane))
  zero_mem' := subset_convexHull _ _ (Set.mem_insert _ _)
  fg' := ⟨insert 0 s, by rw [Finset.coe_insert]⟩

lemma coe_hull (s : Finset Plane) :
    (hull s : Set Plane) = convexHull ℝ (insert 0 (s : Set Plane)) := rfl

lemma mem_hull {s : Finset Plane} {x} (hx : x ∈ s) : x ∈ hull s :=
  subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hx)

lemma vertices_hull_subset (s : Finset Plane) : (hull s).vertices ⊆ insert 0 s :=
  vertices_min _ (by rw [Finset.coe_insert, coe_hull])

lemma hull_le {s : Finset Plane} {K : Cell} : hull s ≤ K ↔ ∀ x ∈ s, x ∈ K :=
  ⟨fun h _ hx => h (mem_hull hx),
   fun h => convexHull_min (Set.insert_subset K.zero_mem fun _ => h _) K.convex⟩

@[simp] lemma hull_vertices : hull K.vertices = K :=
  le_antisymm (hull_le.mpr fun _ hx => K.vertices_subset hx)
    ((K.vertices_subset_iff (hull _).convex).mp (fun _ hx => mem_hull hx))

/-- Segment from 0 to x. -/
def seg (x : Plane) : Cell := hull {x}

lemma coe_seg (x : Plane) : (seg x : Set Plane) = segment ℝ 0 x := by
  rw [seg, coe_hull, Finset.coe_singleton, convexHull_pair]

@[simp] lemma mem_seg (x : Plane) : x ∈ seg x := mem_hull (Finset.mem_singleton_self _)

@[simp] lemma seg_le {x : Plane} {K : Cell} : seg x ≤ K ↔ x ∈ K := by simp [seg, hull_le]

lemma hull_eq_sup (s : Finset Plane) : hull s = s.sup seg :=
  eq_of_forall_ge_iff fun _ => by simp [hull_le]

@[simp] lemma hull_insert (x : Plane) (s : Finset Plane) : hull (insert x s) = seg x ⊔ hull s := by
  rw [hull_eq_sup, Finset.sup_insert, hull_eq_sup]

@[simp] lemma hull_singleton (x : Plane) : hull {x} = seg x := rfl

@[simp] lemma hull_empty : hull ∅ = 0 := by simp [hull_eq_sup]

@[simp] lemma seg_zero : seg 0 = 0 := le_antisymm (by simp) (Cell.zero_le _)

@[simp] lemma radius_seg (x : Plane) : (seg x).radius = ‖x‖ := by
  refine le_antisymm (Finset.sup'_le _ _ ?_) ((seg x).norm_le_radius (mem_seg x))
  intro y hy
  have := vertices_hull_subset {x} hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl|rfl <;> simp

/-! ### Minkowski sum and dilation -/

lemma sum_vertices :
    convexHull ℝ ((K.vertices + L.vertices : Finset Plane) : Set Plane) =
      (K : Set Plane) + L := by
  rw [Finset.coe_add, convexHull_add, convexHull_vertices, convexHull_vertices]

instance : Add Cell where
  add K L := {
    carrier := (K : Set Plane) + L
    zero_mem' := by simpa using Set.add_mem_add (s := (K : Set Plane)) (t := L) K.zero_mem L.zero_mem
    fg' := ⟨_, sum_vertices K L⟩
  }

lemma coe_add : ((K + L : Cell) : Set Plane) = (K : Set Plane) + L := rfl

instance : AddCommMonoid Cell where
  nsmul := nsmulRec
  zero_add K := SetLike.ext' (zero_add (K : Set Plane))
  add_zero K := SetLike.ext' (add_zero (K : Set Plane))
  add_assoc K L M := SetLike.ext' (add_assoc (K : Set Plane) L M)
  add_comm K L := SetLike.ext' (add_comm (K : Set Plane) L)

instance : IsOrderedAddMonoid Cell where
  add_le_add_left _ _ h _ := Set.add_subset_add_right h

lemma vertices_add_subset : (K + L).vertices ⊆ K.vertices + L.vertices :=
  vertices_min _ (sum_vertices K L)

lemma radius_add_le : (K + L).radius ≤ K.radius + L.radius := by
  rw [radius_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (norm_add_le ..).trans (add_le_add (K.norm_le_radius hx) (L.norm_le_radius hy))

lemma scaled_vertices (r : ℝ) :
    convexHull ℝ ((K.vertices.image (r • ·) : Finset Plane) : Set Plane) =
      r • (K : Set Plane) := by
  rw [Finset.coe_image]
  change convexHull ℝ (r • _) = _
  rw [convexHull_smul, convexHull_vertices]

instance : SMul ℝ Cell where
  smul r K := {
    carrier := r • (K : Set Plane)
    zero_mem' := ⟨0, K.zero_mem, smul_zero _⟩
    fg' := ⟨_, K.scaled_vertices r⟩
  }

lemma coe_smul (r : ℝ) : ((r • K : Cell) : Set Plane) = r • (K : Set Plane) := rfl

instance : DistribMulAction ℝ Cell where
  one_smul K := SetLike.ext' (one_smul ℝ (K : Set Plane))
  mul_smul a b K := SetLike.ext' (mul_smul a b (K : Set Plane))
  smul_add a K L := SetLike.ext' (smul_add a (K : Set Plane) L)
  smul_zero a := SetLike.ext' (smul_zero a (A := Set Plane))

instance : SMulWithZero ℝ Cell where
  zero_smul K := SetLike.ext' (Set.zero_smul_set K.nonempty)

instance : Module ℝ≥0 Cell where
  add_smul a b K := SetLike.ext' (K.convex.add_smul a.coe_nonneg b.coe_nonneg)
  zero_smul K := zero_smul ℝ K

lemma vertices_smul_subset (r : ℝ) : (r • K).vertices ⊆ K.vertices.image (r • ·) :=
  vertices_min _ (K.scaled_vertices r)

end Cell

end OAI.NumberTheory.ExtendedRiemannHypothesis
