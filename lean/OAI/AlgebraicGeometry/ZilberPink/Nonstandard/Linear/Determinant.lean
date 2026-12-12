module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix

/-!
# Determinants
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix Function

private lemma byVolume {R I : Type} [CommRing R] [e : DecidableEq I] [Fintype I]
    (d : Matrix I I R → R)
    (one : d 1 = 1)
    (add : ∀ i (X : Matrix I I R) x y,
      d (X.updateRow i (x+y)) = d (X.updateRow i x) + d (X.updateRow i y))
    (mul : ∀ i (X : Matrix I I R) (c : R) x,
      d (X.updateRow i (c • x)) = c * d (X.updateRow i x))
    (alt : ∀ i j, i ≠ j → ∀ X : Matrix I I R, X.row i = X.row j → d X = 0) :
    ∀ X, X.det = d X := by
  let f : (I → R) [⋀^I]→ₗ[R] R := {
    toFun := fun X => d (.of X)
    map_update_add' := by
      intro e' X i x y
      obtain rfl : e = e' := Subsingleton.elim ..
      exact add i (.of X) x y
    map_update_smul' := by
      intro e' X i c x
      obtain rfl : e = e' := Subsingleton.elim ..
      exact mul i (.of X) c x
    map_eq_zero_of_eq' := fun X i j h n => alt i j n (.of X) h }
  have hf : f (Pi.basisFun R I) = 1 := by
    change d _ = _
    rw [show Matrix.of (Pi.basisFun R I) = 1 from ?_, one]
    ext i j
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  have eq := f.eq_smul_basis_det (Pi.basisFun R I)
  rw [hf, one_smul, Pi.basisFun_det] at eq
  intro X
  exact congrArg (fun g => DFunLike.coe g X) eq.symm

variable (K : Type) [CommRing K]

lemma asMat_det :
    ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
    (X : iMat K I I), (asMat K I I X).det = ☆X.det := by
  eventually M =>
  intro _ I _ _ _
  obtain ⟨d, hd⟩ : ∃ d : Matrix I I (★ K) → ★ K,
      ∀ X, d (asMat K I I X) = ☆X.det := by
    let e := Equiv.ofBijective (asMat K I I)
      ⟨‡(asMat_injective K) I I, ‡(asMat_surjective K) I I⟩
    refine ⟨(fun X : iMat K I I => ☆X.det) ∘ e.symm, fun X => ?_⟩
    rw [Function.comp_apply, show asMat K I I X = e X from rfl, e.symm_apply_apply]
  suffices h : ∀ A, A.det = d A from fun X => (h _).trans (hd X)
  apply byVolume
  · lin_simp [hd]
    transfer
    exact det_one
  · intro i
    lin_simp [hd]
    transfer
    exact fun _ _ _ => det_updateRow_add ..
  · intro i
    lin_simp [hd]
    transfer
    exact fun _ _ _ => det_updateRow_smul ..
  · intro i j ne
    lin_simp [hd]
    lin_hyps [(toIx I).injective.ne ne]
    transfer
    exact fun ne _ => det_zero_of_row_eq ne

lin_rule asMat_det

lemma asMat_adjugate :
    ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
    (X : iMat K I I),
    (asMat K I I X).adjugate = asMat K I I ✧X.adjugate := by
  eventually M =>
  intro _ I _ _ _ X
  ext i j
  rw [adjugate_apply]
  lin_transfer
  rw [adjugate_apply]

lemma asMat_cramer :
    ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
    (X : iMat K I I) (x : iVec K I),
    (asMat K I I X).cramer (asVec K I x) = asVec K I ✧(X.cramer x) := by
  eventually M =>
  intro _ I _ _ _ X x
  ext i
  rw [cramer_apply]
  lin_transfer
  rw [cramer_apply]

lin_rule asMat_adjugate, asMat_cramer

lemma star_isUnit (R : Type) [Monoid R] :
    ∀ᵂ M, ∀ [HasMonoid M R] (x : ★ R), IsUnit x ↔ ☆(IsUnit x) := by
  eventually M =>
  intro _ x
  rw [isUnit_iff_exists]
  transfer
  exact isUnit_iff_exists.symm

lemma star_ringInverse (R : Type) [Semiring R] :
    ∀ᵂ M, ∀ [HasSemiring M R] (x : ★ R), Ring.inverse x = ☆(Ring.inverse x) := by
  eventually M =>
  intro _ x
  by_cases h : IsUnit x
  · apply h.mul_right_inj.mp
    rw [Ring.mul_inverse_cancel _ h]
    rw [‡(star_isUnit R)] at h
    transfer [h]
    rw [Ring.mul_inverse_cancel _ h]
  · rw [Ring.inverse_non_unit _ h]
    rw [‡(star_isUnit R)] at h
    transfer [h]
    rw [Ring.inverse_non_unit _ h]

lin_rule star_isUnit, star_ringInverse

lemma asMat_inv :
    ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
    (X : iMat K I I), (asMat K I I X)⁻¹ = asMat K I I ✧(X⁻¹) := by
  eventually M =>
  intro _ I _ _ _ X
  rw [Matrix.inv_def]
  lin_transfer
  rw [Matrix.inv_def]

lin_rule asMat_inv

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
