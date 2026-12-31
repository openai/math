module

public import Mathlib.FieldTheory.SeparablyGenerated

/-! One-variable residue field algebra. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Cardinal

variable (k R : Type) [Field k] [Field R] [Algebra k R]

structure Line : Prop where
  ft : Algebra.EssFiniteType k R
  dim : Algebra.trdeg k R = 1

variable {k R}

lemma Line.up (h : Line k R) (S : Type) [Field S] [Algebra k S]
    [Algebra R S] [IsScalarTower k R S] [FiniteDimensional R S] :
    Line k S := by
  have := h.ft
  exact ⟨.comp _ R _, by rw [← trdeg_add_eq k R, h.dim, trdeg_eq_zero, add_zero]⟩

lemma Line.iso (h : Line k R) {S : Type} [Field S] [Algebra k S] (e : R ≃ₐ[k] S) :
    Line k S := by
  let := e.toAlgHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  have : FiniteDimensional R S :=
    Module.Finite.of_surjective (Algebra.linearMap R S) e.surjective
  exact h.up S

lemma Line.separating (h : Line k R) [PerfectField k] :
    ∃ t : R, Transcendental k t ∧ FiniteDimensional k⟮t⟯ R ∧ Algebra.IsSeparable k⟮t⟯ R := by
  have := h.ft
  obtain ⟨s,tb,sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k R
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by
    have q := tb.cardinalMk_eq_trdeg
    rw [mk_fintype, Fintype.card_coe, h.dim] at q
    exact_mod_cast q)
  rw [Finset.coe_singleton] at sep
  have : Algebra.EssFiniteType k⟮x⟯ R := .of_comp k _ _
  exact ⟨x,tb.1.transcendental ⟨x,by simp⟩,Algebra.finite_of_essFiniteType_of_isAlgebraic,sep⟩

lemma Line.simple {t : R} (ht : Transcendental k t) (e : k⟮t⟯ = ⊤) : Line k R := by
  constructor
  · exact fg_top_iff.mp ⟨{t}, by simpa using e⟩
  have ind : AlgebraicIndependent k (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have tb : IsTranscendenceBasis k (fun _ : Unit => t) := by
    apply ind.isTranscendenceBasis_iff_isAlgebraic.mpr
    rw [Set.range_const]
    let A := Algebra.adjoin k ({t} : Set R)
    constructor
    intro x
    change IsAlgebraic A x
    induction show x ∈ k⟮t⟯ by rw [e]; trivial using adjoin_induction with
    | mem y hy =>
        exact isAlgebraic_algebraMap (A := R) (⟨y,Algebra.subset_adjoin hy⟩ : A)
    | algebraMap y =>
        exact isAlgebraic_algebraMap (A := R) (⟨_,A.algebraMap_mem y⟩ : A)
    | add _ _ _ _ h g => exact h.add g
    | mul _ _ _ _ h g => exact h.mul g
    | inv _ _ h => exact h.inv
  simpa using tb.cardinalMk_eq_trdeg.symm

end OAI.AlgebraicGeometry.Langlands.Stability
