module

public import OAI.NumberTheory.Langlands.AG.Cy.RelationMap
public import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding

/-!
# Chow localization
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable [FlatCyclesAPI k]
variable {X Y : Space k} [Good X] [Good Y] {f : X ⟶ Y} {i : ℤ}

open Cy in
lemma flat_surjective (hf : BFlat f 0) [Mono f] :
    Function.Surjective (flatOp f).eval := by
  intro x
  obtain ⟨z,rfl⟩ := classMap_surjective X x
  obtain ⟨w,rfl⟩ := pull_surjective hf (mono_pt_injective f) z
  exact ⟨_,(classMap_pull _ _).symm⟩

variable [FlatAPI k] [ProjLineAPI k] [Mono f]

namespace Cy

lemma lift_rational (hf : BFlat f 0) {z : Cy X} (hz : z ∈ rational X i) :
    ∃ w ∈ rational Y i, pull f w = z := by
  obtain ⟨v,hv,hd,rfl⟩ := mem_rational.mp hz
  have := (ProjLine.pb f).mono_fst_of_mono
  rw [admissible, ← preimage_interior f] at hv
  obtain ⟨w,hw,hd',rfl⟩ := exists_pull (hf.base (ProjLine.pb f).flip)
    (mono_pt_injective _) hv hd
  exact ⟨_,mem_rational.mpr ⟨w,hw,hd',rfl⟩,(boundary_pull hf hw hd').symm⟩

end Cy

variable [CycleRelAPI k]

open Cy in
lemma flat_ker_graded (hf : BFlat f 0) {y : CH Y} (hy : y ∈ grade Y i) :
    (flatOp f).eval y = 0 ↔
      ∃ z ∈ supported (Set.range (ptMap f))ᶜ, z ∈ graded Y i ∧ classMap Y z = y := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := classMap_surj hy
    have h0 : pull f z ∈ rational X i :=
      CycleRelAPI.rational (by simpa using pull_graded hf hz) (by rwa [classMap_pull])
    obtain ⟨w,hw,hp⟩ := lift_rational hf h0
    refine ⟨z-w,(ker_pull hf).mp ?_,(graded Y i).sub_mem hz (graded_rational hw),?_⟩
    · rw [map_sub,hp,sub_self]
    · rw [map_sub,classMap_rational hw,sub_zero]
  · rintro ⟨z,hz,_,rfl⟩
    rw [← classMap_pull, (ker_pull hf).mpr hz, map_zero]

open Cy CycleAPI in
lemma flat_ker (hf : BFlat f 0) {y : CH Y} :
    (flatOp f).eval y = 0 ↔
      ∃ z ∈ supported (Set.range (ptMap f))ᶜ, classMap Y z = y := by
  constructor
  · intro h
    change y ∈ (supported _).map (classMap Y)
    obtain ⟨s,hs⟩ := (split Y).finite_sum y
    rw [← hs s le_rfl]
    apply Submodule.sum_mem
    intro i _
    have h0 : (flatOp f).eval (gradeProj (grade Y) i y) = 0 := by
      rw [(split Y).map_proj (split X), h, map_zero]
      intro _ _ hz
      simpa using hf.degree.eval hz
    obtain ⟨z,hz,_,hm⟩ := (flat_ker_graded hf ((split Y).proj_mem _ _)).mp h0
    exact ⟨z,hz,hm⟩
  · rintro ⟨z,hz,rfl⟩
    rw [← classMap_pull, (ker_pull hf).mpr hz, map_zero]

variable {Z : Space k} [Good Z] {g : Z ⟶ Y}

/-- Localization sequence for a (flat orientation, dim 0) mono and its
(proper) point-injective complement. -/
lemma ch_localization (hf : BFlat f 0) (hg : BProper g) (hi : Function.Injective (ptMap g))
    (hc : Set.range (ptMap g) = (Set.range (ptMap f))ᶜ)
    (y : CH Y) :
    (flatOp f).eval y = 0 ↔ ∃ z, push g z = y := by
  have h : Cy.supported (Set.range (ptMap f))ᶜ =
      (Cy.supported Set.univ).map (Cy.push g) := by
    rw [Cy.push_supported_eq hg hi,Set.image_univ,hc]
  rw [flat_ker hf, h]
  constructor
  · rintro ⟨_,⟨z,_,rfl⟩,rfl⟩
    exact ⟨_,(Cy.classMap_push hg z).symm⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨z,rfl⟩ := Cy.classMap_surjective Z z
    exact ⟨_,⟨z,Cy.supported_univ,rfl⟩,Cy.classMap_push hg z⟩

lemma ch_localization_graded (hf : BFlat f 0) (hg : BProper g)
    (hi : Function.Injective (ptMap g))
    (hc : Set.range (ptMap g) = (Set.range (ptMap f))ᶜ)
    {y : CH Y} (hy : y ∈ grade Y i) :
    (flatOp f).eval y = 0 ↔ ∃ z ∈ grade Z i, push g z = y := by
  rw [ch_localization hf hg hi hc]
  constructor
  · rintro ⟨z,hz⟩
    let hzsplit := CycleAPI.split Z
    refine ⟨_,hzsplit.proj_mem i z,?_⟩
    rw [hzsplit.map_proj (CycleAPI.split Y) _ (fun _ _ => push_grade hg), hz,
      (CycleAPI.split Y).proj_self hy]
  · rintro ⟨z,_,hz⟩
    exact ⟨z,hz⟩

end OAI.NumberTheory.Langlands.AG
