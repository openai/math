module

public import OAI.NumberTheory.BSD.C05.Energy.Rebase.EI
public import OAI.NumberTheory.BSD.C11.A.Center.Fee
import OAI.NumberTheory.BSD.C11.A.Slate.Group
public import OAI.NumberTheory.BSD.C11.A.Slate.Surface

/-!
# EI for the initial degree of a Pick

Realification commutes with rectangular rebase.
-/

public section
open scoped Quaternion Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD

open ShaFiniteness Paints QHerm

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] (β : Set.Ioc (0:ℝ) 1)
variable (M : Matrix ι κ ℍ)

lemma QHerm.dye_cong (A : QHerm κ) :
    dye β (A.cong M) = monoPush β M.qreal (dye β A) := by
  funext ⟨⟩
  apply Herm.mat_injective
  simp only [monoPush_apply, Herm.mat_push, dye_apply, realify_mat, cong_m, Matrix.qreal_mul,
    Matrix.qreal_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma QHerm.wash_monoPush (X : (qPaint κ β).Swatch) :
    wash (monoPush β M.qreal X) = (wash X).cong M := by
  apply ext_inner_right ℝ
  intro B
  rw [inner_cong_left, wash_inner, wash_inner, dye_cong, Matrix.qreal_conjTranspose, dot_monoPush]

lemma QDegree.real_rebase {L : Type*} [HeckeWeil.AR.RankLat L] (D : QDegree ι L) :
    (D.rebase M).real β = (D.real β).rebase M.qreal :=
  MatrixDegree.ext _ _ (fun _ => Iff.rfl) fun _ _ => by
    rw [d_real, d_rebase, dye_cong, Matrix.qreal_conjTranspose]
    rfl

lemma Biform.asEuler_rebase (e : BSD.Biform ι) :
    (e.rebase M).asEuler β = rebaseEuler (e.asEuler β) M.qreal :=
  Paints.Biform.ext fun X Y => by
    simp only [asEuler_apply, rebase_apply, rebaseEuler_apply, wash_monoPush]

end

namespace C11.Pick

variable {C : Stage} [C.Tensor] [C.Full] {ℓ : Type} (P : Pick C ℓ)

lemma initial_d (w : Word P.X (Fin 2)) (s : Sheet w.obj) :
    (P.initial.col w).d s = ((P.S.col (w.rebase P.ι)).d s).rebase (w.up P.m) := rfl

variable [C.TensorFlat] [C.TensorVol] {β : Set.Ioc (0:ℝ) 1} (h : P.S.Blue β)
variable (w : Word P.X (Fin 2)) (s : Sheet w.obj)
include h

lemma euler_eq_rebase :
    P.euler w (Nat.card s.idx) = (P.S.euler (w.rebase P.ι) s).rebase (w.up P.m) :=
  Biform.ext_rankOne fun x y => by
    rw [P.euler_rankOne, Biform.rebase_rankOne, Slate.euler_apply, h.e_split]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => by
      rw [w.localize_up_mul, w.localize_up_mul])

lemma initialFee_eq (x) :
    P.initialFee w s x = P.euler w (Nat.card s.idx) (rankOne x) (rankOne x) := by
  rw [P.euler_eq_rebase h, Biform.rebase_rankOne]
  rfl

lemma initial_ei :
    (((P.initial.col w).d s).real β).EI ((P.euler w (Nat.card s.idx)).asEuler β) := by
  rw [P.initial_d, P.euler_eq_rebase h, Biform.asEuler_rebase, QDegree.real_rebase]
  exact (h.bonus (w.rebase P.ι) s).ei.rebase _

lemma initial_rusc [DraftAPI] : (((P.initial.col w).d s).real β).RUSC := by
  rw [P.initial_d, QDegree.real_rebase]
  exact (h.real_rusc (w.rebase P.ι) s).rebase _

end C11.Pick
end OAI.NumberTheory.BSD
