module

public import Mathlib.RingTheory.KrullDimension.Basic
public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import Mathlib.Topology.KrullDimension

/-!
# Dimension via points

Basic API, valid more generally than schemes.
-/

@[expose] public section

open CategoryTheory
open Order Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k k' : Type} [CommRing k] [CommRing k'] {X : Space k} {Y : Space k'}

lemma dim_eq_iSup (X : Space k) :
    dim X = ⨆ x : X.Pt, (dimCl x : WithBot ℕ∞) :=
  krullDim_eq_iSup_coheight

lemma dim_le_iff {d : WithBot ℕ∞} :
    dim X ≤ d ↔ ∀ x : X.Pt, (dimCl x : WithBot ℕ∞) ≤ d := by
  rw [dim_eq_iSup, iSup_le_iff]

lemma dimCl_le_dim (x : X.Pt) : (dimCl x : WithBot ℕ∞) ≤ dim X :=
  dim_le_iff.mp le_rfl x

lemma dimCl_le {x y : X.Pt} (h : x ≤ y) : dimCl y ≤ dimCl x :=
  coheight_anti h

lemma dimCl_add_one_le {x y : X.Pt} (h : x < y) : dimCl y + 1 ≤ dimCl x :=
  coheight_add_one_le h

lemma dimCl_eq_zero {x : X.Pt} : dimCl x = 0 ↔ IsMax x :=
  coheight_eq_zero

lemma dim_eq_bot : dim X = ⊥ ↔ IsEmpty X.Pt :=
  krullDim_eq_bot_iff


namespace Space

/-- Morphisms preserve specializations. -/
lemma ptMap_mono {Y : Space k} (f : X ⟶ Y) : Monotone (ptMap f) :=
  fun _ _ h => Specializes.map h (continuous_ptMap f)

end Space

section Embeddings

variable {f : X.Pt → Y.Pt}

lemma pt_lt_iff (h : IsInducing f) {x y : X.Pt} :
    f x < f y ↔ x < y := by
  simp only [lt_iff_le_not_ge, Space.Pt.le_iff, h.specializes_iff]

lemma pt_strictMono (h : IsInducing f) : StrictMono f :=
  fun _ _ => (pt_lt_iff h).mpr

lemma dim_le_of_inducing (h : IsInducing f) : dim X ≤ dim Y :=
  krullDim_le_of_strictMono f (pt_strictMono h)

lemma dimCl_le_of_inducing (h : IsInducing f) (x : X.Pt) :
    dimCl x ≤ dimCl (f x) :=
  coheight_le_coheight_apply_of_strictMono f (pt_strictMono h) x

lemma dimCl_of_closedEmbedding (h : IsClosedEmbedding f) (x : X.Pt) :
    dimCl (f x) = dimCl x := by
  symm
  refine coheight_eq_of_strictMono _ (pt_strictMono h.isInducing) ?_ x
  intro a b hab
  obtain ⟨a', rfl⟩ : b ∈ Set.range f :=
    Specializes.mem_closed hab.le h.isClosed_range (Set.mem_range_self _)
  exact ⟨a', (pt_lt_iff h.isInducing).mp hab, rfl⟩


lemma height_of_openEmbedding (h : IsOpenEmbedding f) (x : X.Pt) :
    height (f x) = height x := by
  symm
  refine height_eq_of_strictMono _ (pt_strictMono h.isInducing) ?_ x
  intro a b hba
  obtain ⟨a', rfl⟩ : b ∈ Set.range f :=
    Specializes.mem_open hba.le h.isOpen_range (Set.mem_range_self _)
  exact ⟨a', (pt_lt_iff h.isInducing).mp hba, rfl⟩

lemma isMin_of_openEmbedding (h : IsOpenEmbedding f) (x : X.Pt) :
    IsMin (f x) ↔ IsMin x := by
  simp only [← height_eq_zero, height_of_openEmbedding h]

lemma dim_of_homeo (e : X.Pt ≃ₜ Y.Pt) : dim X = dim Y :=
  le_antisymm (dim_le_of_inducing e.isInducing) (dim_le_of_inducing e.symm.isInducing)

lemma dimCl_of_homeo (e : X.Pt ≃ₜ Y.Pt) (x : X.Pt) :
    dimCl (e x) = dimCl x := dimCl_of_closedEmbedding e.isClosedEmbedding x

lemma PureDim.of_homeo {n : ℕ} (h : PureDim X n) (e : X.Pt ≃ₜ Y.Pt) :
    PureDim Y n := by
  rintro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (dimCl_of_homeo e x).trans (h x ((isMin_of_openEmbedding e.isOpenEmbedding _).mp hy))

end Embeddings


namespace Space

variable (A : CommAlgCat.{0} k)

/-- Order identification of affine points with prime ideals. -/
def ptSpecOrder : (Spec A).Pt ≃o PrimeSpectrum A where
  toEquiv := (ptSpec A).toEquiv
  map_rel_iff' := (PrimeSpectrum.le_iff_specializes _ _).trans
    (ptSpec A).isInducing.specializes_iff

lemma ptSpec_le {x y : (Spec A).Pt} :
    ptSpec A x ≤ ptSpec A y ↔ x ≤ y :=
  (ptSpecOrder A).le_iff_le

end Space

section Spec

variable (A : CommAlgCat.{0} k)

lemma dim_spec : dim (Spec A) = ringKrullDim A :=
  krullDim_eq_of_orderIso (Space.ptSpecOrder A)

lemma dimCl_spec (x : (Spec A).Pt) : dimCl x = coheight (Space.ptSpec A x) :=
  (coheight_orderIso (Space.ptSpecOrder A) x).symm

end Spec


lemma pt_le_iff {x y : X.Pt} : x ≤ y ↔ y ∈ closure ({x} : Set X.Pt) :=
  specializes_iff_mem_closure

lemma isMax_iff_closed [T0Space X.Pt] {x : X.Pt} :
    IsMax x ↔ IsClosed ({x} : Set X.Pt) := by
  constructor
  · intro h
    rw [← closure_eq_iff_isClosed, Set.Subset.antisymm _ subset_closure]
    intro y hy
    exact (le_antisymm (h (pt_le_iff.mpr hy)) (pt_le_iff.mpr hy))
  · intro h y hxy
    have : y = x :=
      (show y ∈ ({x} : Set X.Pt) from Specializes.mem_closed hxy h (Set.mem_singleton _))
    exact this.le

section Sober

variable [QuasiSober X.Pt]

lemma dim_eq_topological [T0Space X.Pt] : dim X = topologicalKrullDim X.Pt := by
  calc
    dim X = krullDim X.Ptᵒᵈ := (krullDim_orderDual).symm
    _ = topologicalKrullDim X.Pt :=
      krullDim_eq_of_orderIso (show _ ≃o X.Ptᵒᵈ from (irreducibleSetEquivPoints (α := X.Pt))).symm

lemma pt_isMin_iff {x : X.Pt} :
    IsMin x ↔ closure {x} ∈ irreducibleComponents X.Pt := by
  constructor
  · intro h
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro s hs he
    obtain ⟨y, hy⟩ := QuasiSober.sober hs.closure isClosed_closure
    have hle : s ⊆ closure {y} := by rw [hy.def]; exact subset_closure
    have : y ≤ x := specializes_iff_closure_subset.mpr (Set.Subset.trans he hle)
    exact hle.trans (Specializes.closure_subset (h this))

  · intro h y hy
    exact specializes_iff_closure_subset.mpr
      (h.2 isIrreducible_singleton.closure (Specializes.closure_subset hy))

lemma pt_exists_isMin (x : X.Pt) : ∃ y, IsMin y ∧ y ≤ x := by
  have hx : x ∈ ⋃₀ irreducibleComponents X.Pt := by
    rw [sUnion_irreducibleComponents]; trivial
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨y, hy⟩ := QuasiSober.sober hs.1 (isClosed_of_mem_irreducibleComponents s hs)
  exact ⟨y, pt_isMin_iff.mpr (by rw [hy.def]; exact hs),
    pt_le_iff.mpr (by rw [hy.def]; exact hxs)⟩

lemma PureDim.dimCl_le {n : ℕ} (h : PureDim X n) (x : X.Pt) : dimCl x ≤ n := by
  obtain ⟨y, hy, hle⟩ := pt_exists_isMin x
  exact (AG.dimCl_le hle).trans_eq (h y hy)

lemma PureDim.dim_le {n : ℕ} (h : PureDim X n) : dim X ≤ n :=
  dim_le_iff.mpr fun x => WithBot.coe_le_coe.mpr (h.dimCl_le x)

lemma PureDim.dim_eq [Nonempty X.Pt] {n : ℕ} (h : PureDim X n) : dim X = n := by
  obtain ⟨x⟩ : Nonempty X.Pt := inferInstance
  obtain ⟨y, hy, _⟩ := pt_exists_isMin x
  apply le_antisymm h.dim_le
  exact (WithBot.coe_le_coe.mpr (h y hy).symm.le).trans (dimCl_le_dim y)

end Sober


section Subsets

variable {s t : Set X.Pt} {x : X.Pt} {d : WithBot ℕ∞}

lemma dimSet_le_iff :
    dimSet s ≤ d ↔ ∀ x ∈ s, (dimCl x : WithBot ℕ∞) ≤ d := by
  simp only [dimSet, iSup_le_iff]

lemma dimCl_le_dimSet (hx : x ∈ s) : (dimCl x : WithBot ℕ∞) ≤ dimSet s :=
  dimSet_le_iff.mp le_rfl x hx

lemma dimSet_le_dim : dimSet s ≤ dim X :=
  dimSet_le_iff.mpr fun _ _ => dimCl_le_dim _

lemma dimSet_mono (h : s ⊆ t) : dimSet s ≤ dimSet t :=
  dimSet_le_iff.mpr fun _ hx => dimCl_le_dimSet (h hx)

@[simp] lemma dimSet_eq_bot : dimSet s = ⊥ ↔ s = ∅ := by
  rw [← le_bot_iff, dimSet_le_iff]
  simp [Set.ext_iff]

@[simp] lemma dimSet_empty : dimSet (∅ : Set X.Pt) = ⊥ :=
  dimSet_eq_bot.mpr rfl

@[simp] lemma dimSet_univ : dimSet (Set.univ : Set X.Pt) = dim X :=
  le_antisymm dimSet_le_dim (dim_le_iff.mpr fun _ => dimCl_le_dimSet (Set.mem_univ _))

lemma dimSet_singleton (x : X.Pt) : dimSet {x} = (dimCl x : WithBot ℕ∞) := by
  simp [dimSet]

lemma dimSet_closure_singleton (x : X.Pt) :
    dimSet (closure ({x} : Set X.Pt)) = (dimCl x : WithBot ℕ∞) := by
  apply le_antisymm _ (dimCl_le_dimSet (subset_closure (Set.mem_singleton x)))
  exact dimSet_le_iff.mpr fun _ hx => WithBot.coe_le_coe.mpr (dimCl_le (pt_le_iff.mpr hx))


lemma dimSet_union (s t : Set X.Pt) : dimSet (s ∪ t) = dimSet s ⊔ dimSet t := by
  apply le_antisymm
  · exact dimSet_le_iff.mpr fun _ hx => hx.elim (fun h => le_sup_of_le_left (dimCl_le_dimSet h))
      (fun h => le_sup_of_le_right (dimCl_le_dimSet h))
  · exact sup_le (dimSet_mono Set.subset_union_left) (dimSet_mono Set.subset_union_right)

lemma dimSet_iUnion {ι : Sort*} (s : ι → Set X.Pt) :
    dimSet (⋃ i, s i) = ⨆ i, dimSet (s i) := by
  apply le_antisymm
  · rw [dimSet_le_iff]
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact le_iSup_of_le i (dimCl_le_dimSet hi)
  · exact iSup_le fun i => dimSet_mono (Set.subset_iUnion _ i)

lemma dimSet_range {f : X.Pt → Y.Pt} (h : ∀ x, dimCl (f x) = dimCl x) :
    dimSet (Set.range f) = dim X := by
  apply le_antisymm
  · rw [dimSet_le_iff]
    rintro _ ⟨x, rfl⟩
    rw [h x]
    exact dimCl_le_dim _
  · apply dim_le_iff.mpr
    intro x
    rw [← h x]
    exact dimCl_le_dimSet (Set.mem_range_self _)

end Subsets

end OAI.NumberTheory.Langlands.AG
