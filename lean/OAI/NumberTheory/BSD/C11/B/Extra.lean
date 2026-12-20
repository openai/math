module
public import OAI.NumberTheory.BSD.C11.B.BonusEI
public import OAI.NumberTheory.BSD.C11.B.SlopeTheorem

/-! # Realification of quaternionic stairs, tracking imaginary parts -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace
open QCol Paints

variable {ι : Type} [Fintype ι] (β : Set.Ioc (0:ℝ) 1)

namespace QDegree
open QHerm HeckeWeil.AR

def turn (x : QCol ι) (q : ℍ) : QCol ι :=
  x * (Matrix.of (fun (_ _ : Unit) => q))

private lemma turn_mix (x y : QCol ι) (q : ℍ) (A : QHerm ι) :
    (A.mix (turn x q) y).re = ⟪q, A.mix x y⟫ := by
  rw [mix, turn, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_apply, Fintype.sum_unique]
  rw [← Matrix.mul_assoc xᴴ, real_inner_comm, Quaternion.inner_def]
  change (star q * A.mix x y).re = _
  rw [Quaternion.re_mul, Quaternion.re_mul]; ring

/-- Mixed swatches for imaginary coordinates. -/
def extra : (qPaint ι β).Extra (Fin 3) :=
  fun _ x y j => (qPaint ι β).mix () (realEquiv (turn (realEquiv.symm x) (qb j.succ))) y

private lemma imag (q : ℍ) :
    ∑ j : Fin 3, ⟪qb j.succ, q⟫^2 = ‖q‖^2 - q.re^2 := by
  rw [← real_inner_self_eq_norm_sq, ← qb.sum_inner_mul_inner]
  conv_rhs => lhs; rw [Fin.sum_univ_succ]
  have h : ⟪1, q⟫ = q.re := by rw [real_inner_comm, Quaternion.inner_def, star_one, mul_one]
  simp only [← real_inner_comm q, qb_zero, h, sq, add_sub_cancel_left]

variable {L : Type*} [RankLat L] (D : QDegree ι L) (g : Grading L)

lemma extraBonus_real (x y : QCol ι) :
    (D.real β).extraBonus (extra β) g () (realEquiv x) (realEquiv y) =
      β.val * ∑ i, total (g.Cell i) *
        (‖(D.cellMean g i).mix x y‖^2 - ((D.cellMean g i).mix x y).re^2) := by
  simp only [MatrixDegree.extraBonus, extra, LinearEquiv.symm_apply_apply, MatrixDegree.squareMean,
    cellMean_real, mix_dot_dye, turn_mix]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, imag]

lemma stairBonus_real (x y : QCol ι) :
    (D.real β).stairBonus (extra β) g () (realEquiv x) (realEquiv y) =
      β.val * D.mixSq g x y := by
  simp only [MatrixDegree.stairBonus, extraBonus_real, MatrixDegree.squareMean,
    cellMean_real, mix_dot_dye, mul_sub, Finset.sum_sub_distrib, mixSq]
  ring

lemma Stairs.real {e : BSD.Biform ι} (h : D.Stairs β.val e)
    (hs : ∀ X Y, e X Y = e Y X) :
    (D.real β).Stairs (e.asEuler β) (extra β) := by
  intro i x y X hx px J _ _ U a _ hu ha g gp gr hsup
  cases i
  obtain ⟨x, rfl⟩ := realEquiv.surjective x
  obtain ⟨y, rfl⟩ := realEquiv.surjective y
  rw [view_real D hx.nonneg] at hsup ⊢
  have k := wash_mono px
  rw [wash_probe, LinearEquiv.symm_apply_apply] at k
  rw [view_real D (add_nonneg hx.nonneg ((qPaint ι β).probe_nonneg _ _)),
    Biform.asEuler_apply, hs, stairBonus_real]
  simp only [map_add, wash_probe, LinearEquiv.symm_apply_apply, d_real, probe_dot_dye]
  exact h x y _ (wash_pd hx) k J U a hu ha g gp gr hsup

open C10
variable (e : BSD.Biform ι)

/-- Euler form upgraded by the imaginary-part bonus on this grading. -/
def upgraded : (qPaint ι β).Euler :=
  e.asEuler β + ∑ i, total (g.Cell i) •
    ((qPaint ι β).price (dye β (D.cellMean g i)) -
      (contract β.val⁻¹ (D.cellMean g i)).asEuler β)

lemma upgraded_symm (hs : ∀ X Y, e X Y = e Y X) (X Y) :
    D.upgraded β g e X Y = D.upgraded β g e Y X := by
  simp only [upgraded, Paints.Biform.add_apply, Paints.Biform.sum_apply, Paints.Biform.smul_apply,
    Paints.Biform.sub_apply, BSD.Biform.asEuler_apply]
  refine congrArg₂ (· + ·) (hs ..) (Finset.sum_congr rfl fun i _ => ?_)
  rw [contract_symm, Paint.price_symm]

lemma upgraded_probe (x y : QCol ι) :
    D.upgraded β g e ((qPaint ι β).probe () (realEquiv x))
        ((qPaint ι β).probe () (realEquiv y)) =
      e (rankOne x) (rankOne y) + β.val * ∑ i, total (g.Cell i) *
        (‖(D.cellMean g i).mix x y‖^2 - ((D.cellMean g i).mix x y).re^2) := by
  simp only [upgraded, Paints.Biform.add_apply, Paints.Biform.sum_apply,
    BSD.Biform.asEuler_probe, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Paints.Biform.smul_apply, Paints.Biform.sub_apply, Paint.price_probe,
    BSD.Biform.asEuler_probe, contract_rankOne, inv_inv, probe_dot_dye, probe_dot_dye,
    mix_dot_dye, ← norm_mix]
  ring

lemma covered_upgraded :
    (D.real β).Covered (e.asEuler β) (extra β) g (D.upgraded β g e) where
  same i x y := by
    cases i
    obtain ⟨x, rfl⟩ := realEquiv.surjective x
    obtain ⟨y, rfl⟩ := realEquiv.surjective y
    rw [upgraded_probe, BSD.Biform.asEuler_probe, extraBonus_real]
  other ne := (ne rfl).elim

end QDegree
end OAI.NumberTheory.BSD
