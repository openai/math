module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
public import OAI.NumberTheory.Langlands.AG.SpaceResidue

import OAI.NumberTheory.Langlands.AG.PointEq
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Zero locus of a section
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space
namespace QC.Sec

variable {k : Type} [CommRing k] {X Y : Space k} {M N : QC X} (s : M.Sec)

/-- Subfunctor of strict zeros. -/
def zeros : Subsp X where
  mem x := s.eval x = 0
  map φ _ h := by rw [← s.naturality φ rfl, h, M.map_zero']

@[simp] lemma mem_zeros {A : CommAlgCat.{0} k} {x : X A} :
    s.zeros.mem x ↔ s.eval x = 0 := Iff.rfl

lemma zeros_pull (f : Y ⟶ X) : (s.pull f).zeros = s.zeros.preimage f := rfl

lemma zeros_map (f : M ⟶ N) : s.zeros ≤ (s.map f).zeros := by
  intro _ x h
  change f.app x (s.eval x) = 0
  rw [(mem_zeros _).mp h,f.app_zero]

lemma zeros_iso (e : M ≅ N) : (s.map e.hom).zeros = s.zeros := by
  refine le_antisymm ?_ (s.zeros_map _)
  simpa only [← map_comp, e.hom_inv_id, map_id] using (s.map e.hom).zeros_map e.inv

/-- Underlying point set of zeros. -/
def zeroSet : Set X.Pt := Set.range (ptMap s.zeros.ι)

lemma mem_zeroSet {A : CommAlgCat.{0} k} {x : X A} (h : s.eval x = 0) (p : PrimeSpectrum A) :
    point x p ∈ s.zeroSet :=
  ⟨point (X := s.zeros.space) ⟨x,h⟩ p, rfl⟩

lemma zeroSet_subset : s.zeroSet ⊆ s.nonvanishingᶜ := by
  rintro _ ⟨x,rfl⟩
  cases x with
  | point A x p =>
    obtain ⟨x,hx⟩ := x
    rintro ⟨B,y,q,e,t,ht⟩
    change point y q = point x p at e
    obtain ⟨K,_,_,φ,ψ,hφ,-,e'⟩ := (point_eq_iff_field ..).mp e
    let tφ : M.obj y →ₛₗ[φ.hom.toRingHom] CommAlgCat.of k K :=
      φ.hom.toRingHom.toSemilinearMap.comp t
    obtain ⟨u,hu,-⟩ := M.isBC φ e' tφ
    rw [mem_zeros] at hx
    have h : s.eval (X.map ψ x) = 0 := by
      rw [← s.naturality ψ rfl, hx, M.map_zero']
    apply ht
    rw [← hφ, mem_primeMap]
    change tφ (s.eval y) = 0
    refine (hu _).symm.trans ?_
    rw [QC.mapL_apply, s.naturality, h, map_zero]

variable {K : Type} [Field K] [Algebra k K]

lemma nonvanishing_field (x : X (CommAlgCat.of k K)) :
    point x ⊥ ∈ s.nonvanishing ↔ s.eval x ≠ 0 := by
  refine ⟨fun h he => s.zeroSet_subset (s.mem_zeroSet he ⊥) h, fun hx => ?_⟩
  obtain ⟨t,ht⟩ := Module.Projective.exists_dual_ne_zero K hx
  exact ⟨_,x,⊥,rfl,t,ht⟩

lemma zeroSet_eq : s.zeroSet = s.nonvanishingᶜ := by
  refine s.zeroSet_subset.antisymm ?_
  intro x
  induction x using Pt.inductionField with
  | point K x =>
    rw [Set.mem_compl_iff, nonvanishing_field, not_not]
    exact fun h => s.mem_zeroSet h _

lemma zeroSet_field (x : X (CommAlgCat.of k K)) :
    point x ⊥ ∈ s.zeroSet ↔ s.eval x = 0 := by
  rw [zeroSet_eq, Set.mem_compl_iff, nonvanishing_field, not_not]

lemma zeroSet_pull (f : Y ⟶ X) : (s.pull f).zeroSet = ptMap f ⁻¹' s.zeroSet := by
  ext y
  induction y using Pt.inductionField with
  | point K y => rw [zeroSet_field,Set.mem_preimage,ptMap_point,zeroSet_field]; rfl

lemma isClosed_zeroSet (h : M.IsBundle) : IsClosed s.zeroSet := by
  rw [zeroSet_eq]
  exact (s.isOpen_nonvanishing h).isClosed_compl

lemma zeroSet_map (f : M ⟶ N) : s.zeroSet ⊆ (s.map f).zeroSet := by
  rw [zeroSet_eq, zeroSet_eq]
  exact Set.compl_subset_compl.mpr (s.nonvanishing_map_subset f)

lemma zeroSet_iso (e : M ≅ N) : (s.map e.hom).zeroSet = s.zeroSet := by
  rw [zeroSet_eq, zeroSet_eq, nonvanishing_map_iso]

end QC.Sec
end OAI.NumberTheory.Langlands.AG
