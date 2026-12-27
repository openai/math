module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine.Group
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Induction
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine
open BSD.Common _root_.Representation Representation IntermediateField

variable {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    {k : Type} [Field k] [Finite k]
    (A : AV K) (e : Gal(F/K) ≃* Γ k) (χ : U e →* ℂ)

private lemma top_rank :
    (A.bc (algebraMap K (fixedField (⊤ : Subgroup Gal(F/K))))).rank = A.rank := by
  rw [IsGalois.fixedField_top]
  let b := botEquiv K F
  let r : A.pts (⊥ : IntermediateField K F) ≃+ A.pts K :=
    { A.mapPts b.toAlgHom with
      invFun := A.mapPts b.symm.toAlgHom
      left_inv := fun x => by simp [GS.mapPts_mapPts]
      right_inv := fun x => by simp [GS.mapPts_mapPts] }
  exact r.toIntLinearEquiv.finrank_eq

abbrev induced : FiniteRep ℂ Gal(F/K) :=
  .of (coind (U e).subtype (line χ))

theorem gap (h : χ ≠ 1) :
    (A.bc (algebraMap K (fixedField (D e)))).rank =
      A.rank + A.twistMultiplicity 1 (induced e χ).ρ := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add, ← sub_eq_iff_eq_add, ← Rational.perm_multiplicity]
  refine (Rational.multiplicity A (.of (perm ℂ (D e))) (induced e χ)
    (fun _ : Unit => ⊤) (fun _ => 1) ?_).trans ?_
  · intro g
    change (perm ℂ (D e)).character g -
      (coind (U e).subtype (line χ)).character g = _
    rw [char_iso (affine e h).choose, character_prod, Pi.add_apply, add_sub_cancel_right]
    have : Subsingleton (Gal(F/K) ⧸ (⊤ : Subgroup Gal(F/K))) := by
      constructor
      intro x y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      exact QuotientGroup.eq.mpr trivial
    have : Unique { x : Gal(F/K) ⧸ (⊤ : Subgroup Gal(F/K)) // g • x = x } :=
      ⟨⟨⟨default, Subsingleton.elim ..⟩⟩, fun _ => Subsingleton.elim ..⟩
    simp [character_perm, permCount]
    simp [Representation.character, Representation.trivial]
  · simp only [Fintype.sum_unique, Rat.cast_one, one_mul, top_rank]

omit [IsGalois K F] in
theorem dim_induced :
    (induced e χ).dim = Nat.card k - 1 := by
  classical
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_card_units_add_one k, Nat.add_sub_cancel]
  exact ((transversal e).equiv (line χ) (U e).subtype_injective).finrank_eq.trans
    (Module.finrank_fintype_fun_eq_card ℂ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine
