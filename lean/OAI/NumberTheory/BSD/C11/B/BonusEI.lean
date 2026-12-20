module
public import OAI.NumberTheory.BSD.C11.B.Dye
public import OAI.NumberTheory.BSD.C11.B.QCell
public import OAI.NumberTheory.BSD.C05.Energy.EI
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Stairs

/-! # Quaternionic Euler inequality and grading bonus -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Matrix Matrix.Norms.Frobenius Quaternion

namespace OAI.NumberTheory.BSD

open Paints HeckeWeil.AR QHerm

variable {ι : Type} [Fintype ι] (β : Set.Ioc (0:ℝ) 1)

namespace Biform

/-- Euler form associated to a quaternionic biform. -/
def asEuler (e : BSD.Biform ι) (β : Set.Ioc (0:ℝ) 1) : (qPaint ι β).Euler :=
  Paints.Biform.ofLinear (e.real β)

lemma asEuler_apply (e : BSD.Biform ι) (X Y) :
    e.asEuler β X Y = e (wash X) (wash Y) := rfl

lemma asEuler_probe (e : BSD.Biform ι) (x y : QCol ι) :
    e.asEuler β ((qPaint ι β).probe () (QCol.realEquiv x))
      ((qPaint ι β).probe () (QCol.realEquiv y)) = e (rankOne x) (rankOne y) := by
  rw [asEuler_apply, wash_probe, wash_probe]
  simp

end Biform

namespace QDegree

variable {L : Type*} [RankLat L]

lemma cellMean_real (D : QDegree ι L) (β : Set.Ioc (0:ℝ) 1) (g : Grading L) (i) :
    (D.real β).cellMean g i = dye β (D.cellMean g i) := by
  simp [MatrixDegree.cellMean, cellMean]

/-- EI on the realified matrix degree. Additionally, an imaginary-part
improvement of its Euler form is valid on usable gradings. -/
structure BonusEI (D : QDegree ι L) (β : Set.Ioc (0:ℝ) 1) (e : BSD.Biform ι) : Prop where
  ei : (D.real β).EI (e.asEuler β)
  graded (g : Grading L) (hg : (D.real β).GradingRegular g)
    (hu : ((D.real β).graded hg).Usable) :
    ∃ e', ((D.real β).graded hg).EI e' ∧ ∀ x y : QCol ι,
      e' ((qPaint ι β).probe () (QCol.realEquiv x)) ((qPaint ι β).probe () (QCol.realEquiv y)) =
        e (rankOne x) (rankOne y) + β.val * ∑ i, total (g.Cell i) *
          (‖(D.cellMean g i).mix x y‖^2 - ((D.cellMean g i).mix x y).re^2)

end QDegree

open QCol

namespace QHerm

lemma probe_dot_dye (x : QCol ι) (A : QHerm ι) :
    (qPaint ι β).probe () (realEquiv x) ⬝ₘ dye β A = A.eval x := by
  rw [← wash_inner, wash_probe, LinearEquiv.symm_apply_apply, real_inner_comm, inner_rankOne]

lemma mix_dot_dye (x y : QCol ι) (A : QHerm ι) :
    (qPaint ι β).mix () (realEquiv x) (realEquiv y) ⬝ₘ dye β A = (A.mix x y).re := by
  rw [Paint.mix_dot, re_mix, ← dotProduct_realEquiv, realEquiv_mul, dye_apply, realify_mat]

end QHerm

end OAI.NumberTheory.BSD
