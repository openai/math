module

public import OAI.NumberTheory.Langlands.AG.AmpleCut
public import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
public import OAI.NumberTheory.Langlands.AG.QC.TensorIso

/-!
# Triviality of lines
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space QC

variable {k : Type} [CommRing k] {X Y : Space k} {L : Line X}

namespace QC.Sec

lemma isIso_hom_of_univ (s : L.sheaf.Sec) (hs : s.nonvanishing = Set.univ) :
    IsIso s.hom := by
  apply isIso_of_app_bijective
  intro A x
  obtain ⟨e, he⟩ := (s.away_mem_line x).mp (fun _ ↦ hs.symm ▸ Set.mem_univ _)
  constructor
  · intro a b h
    rw [hom_app, hom_app, ← he] at h
    have h' := congrArg e.coeff h
    rwa [e.coeff_smul, e.coeff_smul, e.coeff_vec, mul_one, mul_one] at h'
  · intro m
    exact ⟨e.coeff m, by rw [hom_app, ← he, e.coeff_smul_vec]⟩

lemma isIso_right_of_univ (s : L.sheaf.Sec) (hs : s.nonvanishing = Set.univ) (M : QC X) :
    IsIso (s.right M) := by
  have := s.isIso_hom_of_univ hs
  have e : s.right M = (tensorRid M).inv ≫ tensorHom (𝟙 M) s.hom :=
    hom_ext fun _ _ _ ↦ by
      rw [right_app, comp_app, tensorRid_inv_app, tensorHom_app_tmul, id_app, hom_app, one_smul]
  rw [e]
  exact ((tensorRid M).symm ≪≫ tensorIso (.refl M) (asIso s.hom)).isIso_hom

lemma isIso_pull_right_of_subset (s : L.sheaf.Sec) {j : Y ⟶ X}
    (hs : Set.range (ptMap j) ⊆ s.nonvanishing) (M : QC X) :
    IsIso ((QC.pull j).map (s.right M)) := by
  have he : (s.pull j).nonvanishing = Set.univ := by
    rw [s.nonvanishing_pull L.isLine.isBundle, Set.preimage_eq_univ_iff]
    exact hs
  rw [pull_right]
  exact isIso_right_of_univ (L := L.pull j) _ he _

end QC.Sec

namespace Pic

variable {ξ : Pic X} {U : Set X.Pt}

lemma cut_univ : ξ.Cut Set.univ ↔ ξ = 0 := by
  constructor
  · rintro ⟨L, s, rfl, hs⟩
    have := s.isIso_hom_of_univ hs
    exact (L.cls_eq_zero_iff).mpr ⟨(asIso s.hom).symm⟩
  · rintro rfl
    let L := Line.one X
    let s : L.sheaf.Sec := Sec.ofHom (𝟙 (unit X))
    refine ⟨L, s, rfl, Set.eq_univ_of_forall fun p ↦ ?_⟩
    cases p with
    | point A x q =>
      exact ⟨_, x, q, rfl, LinearMap.id, q.isPrime.one_notMem⟩

lemma Cut.pull_eq_zero (h : ξ.Cut U) {j : Y ⟶ X} (hs : Set.range (ptMap j) ⊆ U) :
    Pic.pull j ξ = 0 := by
  have := h.pull j
  rwa [Set.preimage_eq_univ_iff.mpr hs, cut_univ] at this

end Pic
end OAI.NumberTheory.Langlands.AG
