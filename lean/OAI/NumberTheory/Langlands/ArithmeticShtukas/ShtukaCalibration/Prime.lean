module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dictionary

/-!
# Shtuka labels at a donor prime

Auxiliary calibration for P5 ("X" exterior statement review).
At every donor's parameters, use `Shtuka` with `l.ground.k`
as algebraic closure of 𝔽_p and `l.perm` as shift on labels.
Here we check that these labels are exactly the embeddings to Laurent,
and the shift is Frobenius.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.ShtukaCalibration

open ArithmeticGeometry.Langlands

open Matrix MGL _root_.OAI.NumberTheory.Langlands.Witt LatticeModifications
open scoped Laurent.PAdic

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

private lemma cp_all (ι : S.E →ₐ[ℚ] Cp p) :
    Function.Surjective (fun σ : S.Emb => ι.comp σ) := by
  apply Function.Bijective.surjective
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun σ σ' h => AlgHom.ext fun x =>
    ι.injective (congrArg (· x) h), ?_⟩
  rw [AlgHom.card ℚ F (Cp _)]
  obtain ⟨f⟩ := S.emb_nonempty
  apply AlgHom.card_of_splits
  intro x
  rw [← minpoly.algHom_eq f f.injective x]
  exact Normal.splits inferInstance _

private def labelMap (D : l.Dictionary) (σ : S.Emb) : F →+* CpUnram p :=
  (D.emb σ).toRingHom.comp (algebraMap ..)

private lemma label_bij (D : l.Dictionary) :
    Function.Bijective (labelMap l D) := by
  let ι := ((algebraMap (QpBar p) (Cp p)).comp l.τ.toRingHom).toRatAlgHom
  have h (σ) (x) : CpUnram.theta p (labelMap l D σ x) = ι (σ x) := D.theta_emb σ x
  constructor
  · intro σ σ' he
    exact AlgHom.ext fun x => ι.injective (by change ι _ = ι _; rw [← h, ← h, he])
  · intro f
    let g := ((CpUnram.theta p).toRingHom.comp f).toRatAlgHom
    obtain ⟨σ, hσ⟩ := cp_all ι g
    refine ⟨σ, RingHom.ext fun x => (CpUnram.theta p).injective ?_⟩
    exact (h _ _).trans (congrArg (· x) hσ)

private lemma label_shift (D : l.Dictionary) (σ : S.Emb) (x : F) :
    labelMap l D (l.perm σ) x = Laurent.frob (labelMap l D σ x) := by
  by_cases hx : x = 0
  · simp [hx]
  let g : AtPrime S.n F p := fun v =>
    GeneralLinearGroup.scalar _ (Units.mk0 (algebraMap F _ x) ((map_ne_zero _).mpr hx))
  let i : Fin S.n := 0
  have e (s : S.Emb) : (J.gauge (l.rise g) s).val i i = labelMap l D s x := by
    rw [D.gauge_rise]
    change D.emb s (Matrix.scalar (Fin S.n) (algebraMap F _ x) i i) = _
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    rfl
  rw [← e, ← e]
  exact (J.fixed_entry _ _ _ _).symm

theorem labels [HaveDictionary] :
    ∃ e : S.Emb ≃ (F →+* Laurent p l.ground.k),
      (∀ σ x, CpUnram.theta p (e σ x) =
        algebraMap (QpBar p) _ (l.τ (σ x))) ∧
      (∀ σ x, e (l.perm σ) x = Laurent.frob (e σ x)) := by
  refine ⟨Equiv.ofBijective _ (label_bij l l.dict), ?_, label_shift l l.dict⟩
  exact l.dict.theta_emb

end OAI.NumberTheory.Langlands.ArithmeticShtukas.ShtukaCalibration
