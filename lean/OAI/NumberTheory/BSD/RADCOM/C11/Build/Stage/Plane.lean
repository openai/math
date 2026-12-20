module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.SamplePlanes
public import OAI.NumberTheory.BSD.RADCOM.C11.World.RawGroup
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Restricting to the plane

Pull the quaternionic word system back along the fixed two-column
real substitution with phases. Compatibility uses the block
quaternionic substitution. EI transported by the real one.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Energy C11
open scoped Quaternion

variable {β : Beta} {I R : Type}
  [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

theorem Energy.Subst.euler_sq (s : β.Subst I R) (e : β.Euler I) (x y : R → ℝ) :
    s.euler e (β.sq x) (β.sq y) =
      e (β.sq (s.act x)) (β.sq (s.act y)) := by
  simp only [euler_apply, Beta.sq, push_sq]
  rfl

namespace Energy.Euler

theorem ext_sq {e f : β.Euler I}
    (h : ∀ x y, e (β.sq x) (β.sq y) = f (β.sq x) (β.sq y)) :
    e = f :=
  Euler.ext_probe fun p q => h p.vec q.vec

theorem word_sq (e : β.Euler R) (x y : I × R → ℝ) :
    e.word I (β.sq x) (β.sq y) =
      ∑ i : I, e (β.sq fun j => x (i, j)) (β.sq fun j => y (i, j)) := by
  simp only [word, sum_apply, Subst.euler_sq, Beta.select_act]

theorem correction_val [Nonempty I] (e : β.Euler (Fin 2)) (p : I → PProbe) :
    e.correction.val p = ∑ i, e (β.sq (p i).x) (β.sq (p i).x) :=
  word_sq ..

end Energy.Euler

theorem C11.PProbe.image_cov {σ : Type}
    (A : (Fin 2 → ℝ) →ₗ[ℝ] QCol σ) (p : PProbe) :
    (image A p).cov = (A p.x).cov := by
  have h : QMat.scalar (p.q : ℍ) * (QMat.scalar (p.q : ℍ)).adj = 1 := by
    rw [QMat.adj_scalar, ← QMat.scalar_mul, Quaternion.self_mul_star]
    simp
  apply HMat.ext
  rw [image, HMat.mat_cov, HMat.mat_cov, QMat.adj_mul, QMat.mul_assoc,
    ← QMat.mul_assoc (QMat.scalar _), h, QMat.one_mul]

namespace C11.Sample

variable {C : Sheet} [C.Tensor] (s : Sample C β)

theorem subst_act (x) : s.subst.act x = QMat.coord (s.A x) := by
  rw [subst, Subst.act_ofLinear]
  rfl

theorem e_sq (x y) :
    s.e (β.sq x) (β.sq y) = s.raw.e (s.A x).cov (s.A y).cov := by
  simp only [e, Subst.euler_sq, Beta.qe_sq, subst_act, QMat.split_vec_coord]

theorem e_word (q : I → UQuat) :
    s.e.word I = (s.wordSubst q).euler (β.qe (s.raw.e.word I)) := by
  refine Euler.ext_sq fun x y => ?_
  simp only [Euler.word_sq, e_sq, Subst.euler_sq, wordSubst_act, Beta.qe_sq,
    QMat.split_vec_coord, QEuler.word_combine, Function.comp_apply, PProbe.image_cov]
  rfl

theorem e_amp (q : I → UQuat) (A : (s.W.word I).Col) :
    s.e.amp I A = (s.wordSubst q).euler (β.qe (s.raw.e.amp I A)) := by
  rw [Euler.amp, QEuler.amp, map_smul, map_smul, ← e_word]

theorem pull_words :
    s.plane.words = s.raw.words.pull (PProbe.image s.A) :=
  Words.ext s.plane_words

theorem pull_correction :
    s.e.correction = s.raw.e.correction.pull (PProbe.image s.A) := by
  apply Corr.ext
  intro I _ _ _ p
  change s.e.correction.val p = s.raw.e.correction.val (PProbe.image s.A ∘ p)
  simp only [Euler.correction_val, QEuler.correction_val, Function.comp_apply,
    PProbe.image_cov, e_sq]

private def block : QMat (I × s.σ) (I × Fin 2) :=
  QMat.ofMatrix (Matrix.of fun a b => if a.1 = b.1 then s.A (Pi.single b.2 1) a.2 () else 0)

private theorem block_col (q : I → UQuat) (x : I × Fin 2 → ℝ) :
    s.block (I := I) * PProbe.col q x = combine (PProbe.image s.A ∘ PProbe.arr q x) := by
  apply QMat.ext; rintro ⟨i, a⟩ j
  rw [QMat.mul_apply_fintype, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [combine_apply, Function.comp_apply, PProbe.image, QMat.mul_scalar_apply]
    have hx : (PProbe.arr q x i).x = ∑ k, x (i,k) • Pi.single k (1 : ℝ) := by
      ext k
      simp [Pi.single_apply, PProbe.arr]
    rw [hx, map_sum, QMat.sum_apply, Finset.sum_mul]
    simp [block, PProbe.arr]
  · intro k _ hk; simp [block, hk.symm]
  · simp

theorem compatible : s.plane.Compatible := by
  intro I _ _ _ A x _
  let g := (s.raw.chart I).deg A x
  refine ⟨g.pull s.block, fun q y => ?_⟩
  change ((s.wordSubst q).pull (β.realify g)).quad y = _
  rw [Subst.quad_pull, wordSubst_act, β.realify_quad_coord, HMat.pull_quad, block_col]

variable [C.Length] [C.Complete] [C.Rectangle] [C.Linear KB] {s}

theorem Valid.plane (h : s.Valid) : s.plane.WithEI s.e where
  law := by rw [pull_words]; exact h.raw.law.pull _
  spectator := by rw [pull_words]; exact h.raw.spectator.pull _ (PProbe.image_zero _)
  scalars := by rw [pull_words]; exact Words.Scalars.pull h.raw.scalars _
  compatible := s.compatible
  rk := h.raw.rk
  total := by rw [pull_words]; exact Words.ZeroTotal.pull h.raw.total _
  ei q A := by rw [s.e_amp q]; exact (h.raw.ei _ _).toEI.pull _

end C11.Sample
end OAI.NumberTheory.BSD.RADCOM
