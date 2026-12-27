module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LevelTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Brauer.Brauer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Brauer induction, Artin version
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep

private def spanMonomial : AddSubgroup (GalAbs ℚ → ℂ) where
  carrier := {f | ∃ (I : Type) (_ : Fintype I) (B : I → ArtinTerm) (c : I → ℤ),
    (∀ i, (B i).A.dim = 1) ∧
    ∀ g, f g = ∑ i, (c i : ℂ) * ((B i).A.coind ℚ).character g}
  zero_mem' := by
    exact ⟨Empty, inferInstance, Empty.elim, 0, fun i ↦ i.elim, by simp⟩
  add_mem' := by
    rintro f f' ⟨I,_,B,c,hd,h⟩ ⟨I',_,B',c',hd',h'⟩
    refine ⟨I ⊕ I', inferInstance, Sum.elim B B', Sum.elim c c', ?_, ?_⟩
    · rintro (i|i)
      · exact hd i
      · exact hd' i
    · simp [Fintype.sum_sum_type,h,h']
  neg_mem' := by
    rintro f ⟨I,_,B,c,hd,h⟩
    exact ⟨I,inferInstance,B,-c,hd,by simp [h]⟩

private lemma single_mem (B : ArtinTerm) (h : B.A.dim = 1) :
    (B.A.coind ℚ).character ∈ spanMonomial :=
  ⟨Unit,inferInstance,fun _ ↦ B, fun _ ↦ 1, fun _ ↦ h, by simp⟩

open _root_.Representation Representation IntermediateField

private lemma one_mem {E : Type} [Field E] [NumberField E] [Places E] [a : Algebra ℚ E]
    (V : ArtinRep E) (h : V.dim = 1) :
    (V.coind ℚ).character ∈ spanMonomial := by
  have he : a = DivisionRing.toRatAlgebra := Subsingleton.elim ..
  subst a
  exact single_mem { K := E, A := V } h

variable {L : Type} [Field L] [NumberField L] [Algebra ℚ L] [IsGalois ℚ L]

private lemma monomial_mem {J : Type} [Group J] [Finite J]
    (ψ : J →* Gal(L/ℚ)) (hψ : Function.Injective ψ)
    (U : FiniteRep ℂ J) (hd : U.dim = 1) :
    (FiniteRep.of (Representation.coind ψ U.ρ)).artin.character ∈ spanMonomial := by
  let E := fixedField ψ.range
  have h : E.fixingSubgroup = ψ.range := fixingSubgroup_fixedField _
  have : IsGalois E L := .tower_top_of_isGalois ℚ E L
  let f : E.fixingSubgroup ≃* J :=
    (MulEquiv.subgroupCongr h).trans (MonoidHom.ofInjective hψ).symm
  let e := E.fixingSubgroupEquiv.symm.trans f
  let φ := (AlgEquiv.restrictScalarsHom ℚ : Gal(L/E) →* Gal(L/ℚ))
  have he (τ : Gal(L/E)) : ψ (e τ) = φ τ :=
    congrArg Subtype.val ((MonoidHom.ofInjective hψ).apply_symm_apply
      (MulEquiv.subgroupCongr h (E.fixingSubgroupEquiv.symm τ)))
  let V := U.pull e.toMonoidHom
  have hr : ψ.range.comap (MonoidHom.id _) ≤ φ.range := by
    rintro σ ⟨j,hj⟩
    obtain ⟨τ,rfl⟩ := e.surjective j
    exact ⟨τ,(he τ).symm.trans hj⟩
  have hc : (Representation.coind ψ U.ρ).character = (V.galCoind ℚ).character :=
    char_iso (coindSquare ψ U.ρ e.toMonoidHom (MonoidHom.id _) φ he
      Function.surjective_id hψ hr)
  have heq : (FiniteRep.of (Representation.coind ψ U.ρ)).artin.character =
      (V.galCoind ℚ).artin.character :=
    funext fun g ↦ congrFun hc _
  rw [heq, FiniteRep.character_artin_galCoind]
  exact one_mem V.artin hd

private lemma mem (V : FiniteRep ℂ Gal(L/ℚ)) : V.artin.character ∈ spanMonomial := by
  let D : (Gal(L/ℚ) → ℂ) →+ (GalAbs ℚ → ℂ) :=
    { toFun := fun f ↦ f ∘ GalAbs.quotient IsAlgClosed.lift
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact Brauer.mem (spanMonomial.comap D) (fun _ _ _ ↦ monomial_mem) V

theorem brauer_aux (A : ArtinRep ℚ) :
    ∃ (n : ℕ) (B : Fin n → ArtinTerm) (c : Fin n → ℤ), (∀ i, (B i).A.dim = 1) ∧
      Combo A (fun i => (B i).A.coind ℚ) c := by
  have hm : A.character ∈ spanMonomial := by
    obtain ⟨L,U,rfl⟩ := A.exists_artin
    let := NumberField.of_module_finite ℚ L
    exact mem U
  obtain ⟨I,_,B,c,hd,h⟩ := hm
  let e := (Fintype.equivFin I).symm
  exact ⟨_, B ∘ e, c ∘ e, fun _ ↦ hd _, fun g ↦ (h g).trans
    (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep
