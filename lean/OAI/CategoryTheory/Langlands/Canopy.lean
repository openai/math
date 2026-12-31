module

public import OAI.CategoryTheory.Langlands.Canopy.TensorDefs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Apartments in products of stars

`Canopy.apartment` models an apartment in I (`tensor:apartment`). Its range is a
product of the base with prescribed pairs of rays in a finite list of factors.
-/

@[expose] public section

noncomputable section
namespace OAI.CategoryTheory.Langlands.Canopy

open Geometry.Langlands

variable {E ι α κ : Type}

/-- Apartment model space. -/
abbrev Flat (E κ : Type) := WithLp 2 (E × EuclideanSpace ℝ κ)

section
variable [Fintype κ] (e : κ ↪ ι) (l : κ → Branch.Line α)

/-- Chart for a finite set of factors (via embedding) and a pair of rays per factor. -/
def apartment (x : Flat E κ) : Canopy E ι α where
  base := x.fst
  tree := Finsupp.embDomain e (Finsupp.equivFunOnFinite.symm fun i => l i (x.snd i))

@[simp] theorem apartment_base (x : Flat E κ) :
    (apartment e l x).base = x.fst := rfl

@[simp] theorem apartment_tree (x : Flat E κ) (i : κ) :
    (apartment e l x).tree (e i) = l i (x.snd i) :=
  Finsupp.embDomain_apply_self ..

theorem apartment_outside (x : Flat E κ) {j : ι} (hj : j ∉ Set.range e) :
    (apartment e l x).tree j = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ hj

@[simp] theorem apartment_zero [AddCommGroup E] : apartment e l (0 : Flat E κ) = 0 := by
  refine Canopy.ext rfl ?_
  ext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    simp
  exact apartment_outside _ _ _ hj

theorem apartment_smul [SMul ℝ E] {c : ℝ} (hc : 0 ≤ c) (x : Flat E κ) :
    apartment e l (c • x) = c • apartment e l x := by
  refine Canopy.ext rfl ?_
  ext j
  rw [tree_smul]
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    rw [apartment_tree, apartment_tree]
    exact (l i).mul hc _
  rw [apartment_outside _ _ _ hj, apartment_outside _ _ _ hj, Branch.smul_zero]

theorem apartment_support (x : Flat E κ) :
    (apartment e l x).tree.support ⊆ Finset.univ.map e := by
  intro j hj
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
  exact (Finsupp.mem_support_iff.mp hj (apartment_outside _ _ _ h)).elim

@[simp] theorem dist_apartment [MetricSpace E] (x y : Flat E κ) :
    dist (apartment e l x) (apartment e l y) = dist x y := by
  rw [dist_finset (apartment_support ..) (apartment_support ..), dist_prod_pi, Finset.sum_map]
  simp

theorem isometry_apartment [MetricSpace E] :
    Isometry (apartment (E := E) e l) :=
  Isometry.of_dist_eq (dist_apartment e l)

theorem mem_range_apartment {x : Canopy E ι α} (h : ∀ i, x.tree (e i) ∈ Set.range (l i))
    (h' : ∀ j ∉ Set.range e, x.tree j = 0) :
    x ∈ Set.range (apartment e l) := by
  choose t ht using h
  refine ⟨WithLp.toLp _ (x.base, WithLp.toLp _ t), Canopy.ext rfl ?_⟩
  ext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    rw [apartment_tree]
    exact ht i
  rw [apartment_outside _ _ _ hj, h' j hj]

end

theorem exists_apartment [Nontrivial α] (x y : Canopy E ι α) :
    ∃ (s : Finset ι) (l : s → Branch.Line α),
        let A := apartment (E := E) (Function.Embedding.subtype _) l
        x ∈ Set.range A ∧ y ∈ Set.range A := by
  classical
  let s := x.tree.support ∪ y.tree.support
  choose l u v hx hy using
    fun i : s => Branch.exists_line (x.tree i) (y.tree i)
  refine ⟨s, l, mem_range_apartment _ _ (fun i => ⟨_, hx i⟩) ?_,
    mem_range_apartment _ _ (fun i => ⟨_, hy i⟩) ?_⟩
  · exact fun j hj => Finsupp.notMem_support_iff.mp fun h =>
      hj ⟨⟨j, Finset.mem_union_left _ h⟩, rfl⟩
  · exact fun j hj => Finsupp.notMem_support_iff.mp fun h =>
      hj ⟨⟨j, Finset.mem_union_right _ h⟩, rfl⟩

end OAI.CategoryTheory.Langlands.Canopy
