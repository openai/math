module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.DimensionCertificates
import OAI.AlgebraicGeometry.ZilberPink.AG.QPt
import OAI.AlgebraicGeometry.ZilberPink.AG.Graph

/-!
# Computing affine irreducible components; dimension
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

variable {X : Type} [Var X]

/-- Finite check for the irreducible components
(given an irreducibility check). -/
lemma components_criterion (s : Set X) (l : Finset (Set X)) :
    l = components s ↔ (⋃ t ∈ l, t) = s ∧
      ∀ t ∈ l, ZI t ∧ s ∩ zcl t = t ∧ ∀ u ∈ l, t ⊆ u → t = u := by
  constructor
  · rintro rfl
    simp only [mem_components]
    exact ⟨iUnion_comp s, fun _ h => ⟨h.zi, h.inter_zcl, fun _ => h.eq_of_subset⟩⟩
  rintro ⟨e,h⟩
  have sub t (ht : t ∈ l) : t ⊆ s := e ▸ (fun _ hx => mem_iUnion₂.mpr ⟨t,ht,hx⟩)
  have back t (ht : Comp s t) : t ∈ l := by
    obtain ⟨u,hu,k⟩ := ht.zi.subset_biUnion l.finite_toSet (fun u _ => zc_zcl (s := u))
      (ht.subset.trans (e ▸ iUnion₂_mono fun _ _ => subset_zcl))
    have : t ⊆ u := (h u hu).2.1 ▸ subset_inter ht.subset k
    exact ht.maximal (h u hu).1 this (sub _ hu) ▸ hu
  ext t; rw [mem_components]
  refine ⟨fun ht => ?_, back t⟩
  obtain ⟨u,hu,k⟩ := (h t ht).1.exists_comp (sub t ht)
  rwa [(h t ht).2.2 u (back _ hu) k]

variable {ι : Type} [Finite ι] [ERep ι] [Easy ι]

lemma semi_zi : Can (INPUT s : Set (ι → ℂ), semi (ZI s)) := by
  let := Fintype.ofFinite ι
  eff_intro s
  eff_semi_via ∃ d, ZI s ∧ dimZ s = d
  · eff [semi_cert]
  · simp

lemma semi_components :
    Can (INPUT (s : Set (ι → ℂ)), INPUT l, semi (l = components s)) := by
  eff_intro s l
  rw [components_criterion]
  eff [semi_zi]

@[scoped effect]
lemma eff_components : Eff (components (X := ι → ℂ)) := by
  eff_intro (s,h)
  eff_obtain l hl : FIND l : Finset {t // Coded t}, l.image Subtype.val = components s
  · eff_search
    · use (components s).subtype Coded
      ext t
      simp [Subtype.exists]
      exact fun ht => ⟨ht.zk (coded h).zk, ht.defined (coded h).defined⟩
    · eff
    · eff [semi_components]
  rw [← hl]
  eff

@[scoped effect]
lemma eff_ZI : Eff (ZI (X := ι → ℂ)) := by
  eff_intro s
  rw [← comp_self, ← mem_components]
  eff

@[scoped effect]
lemma eff_Comp : Eff (Comp (X := ι → ℂ)) := by
  eff_intro s t
  rw [← mem_components]
  eff

lemma eff_affine_dimZ : Eff (dimZ (X := ι → ℂ)) := by
  let := Fintype.ofFinite ι
  let f (t : Set (ι → ℂ)) := if ZI t then dimZ t else 0
  have : Eff f := by
    eff_intro t
    eff_cases h : ZI t
    · eff
    · eff_obtain d hd : FIND d, ZI t ∧ dimZ t = d
      · eff_search
        · exact ⟨_,h,rfl⟩
        · eff
        · eff [semi_cert]
      eff_via d
      · eff
      · simp [f,h,hd]
    · rw [show f t = 0 by simp [f,h]]
      eff
  eff_intro s
  eff_via (components s).sup f
  · eff
  · exact (Finset.sup_congr rfl
      (fun _ ht => ite_eq_left (mem_components.mp ht).zi)).trans (dimZ_components s).symm

variable [QForm X] [Code X]

@[scoped effect]
lemma eff_dimZ : Eff (dimZ (X := X)) := by
  eff_intro s
  eff_via dimZ (stamp '' s)
  · eff_apply eff_affine_dimZ
    eff_apply (eff_image_graph Code.graph)
    eff
  · apply dimZ_image_of_graph _ Code.inj.injOn (subset_univ s)
    convert (Code.graph (X := X)).zk using 1
    ext; simp

@[scoped effect]
lemma eff_finite : Eff (Set.Finite (α := X)) := by
  eff_intro s
  rw [← dimZ_eq_zero]
  eff

end OAI.AlgebraicGeometry.ZilberPink.Listing
