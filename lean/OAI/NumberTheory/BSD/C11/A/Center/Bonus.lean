module

public import OAI.NumberTheory.BSD.C11.A.Center.Initial
public import OAI.NumberTheory.BSD.C11.A.Center.Coercive
public import OAI.NumberTheory.BSD.C05.Energy.Grad.API
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Exploiting the quaternionic bonus

The realified matrix degree may be graded with a larger Euler form:
bonus on the imaginary parts of the cell means. The bonus pulls through
restriction to a plane, and yields good lower bounds on Euler coefficients
after shifting by (only) the real parts of the means.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR Paints QHerm QCol
open scoped Matrix Quaternion

namespace Paints.MatrixDegree

variable {ι κ : Type} [Fintype ι] [Fintype κ] {β : Set.Ioc (0:ℝ) 1}
variable {L : Type*} [RankLat L]

lemma rebase_graded (D : MatrixDegree (Paint.mono ι β) L) (M : Matrix ι κ ℝ)
    {g : Grading L} (hg : D.GradingRegular g) :
    (D.graded hg).rebase M = (D.rebase M).graded hg := by
  refine ext _ _ (fun _ => Iff.rfl) fun x hx => ?_
  rw [d_rebase, d_graded _ hx, d_graded (D.rebase M) (hg := hg) hx, map_sum]
  simp only [map_sub, d_rebase]

end Paints.MatrixDegree

variable {ι κ : Type} [Fintype ι] [Fintype κ] (β : Set.Ioc (0:ℝ) 1)

def qTest (x : QCol ι) : (qPaint ι β).Swatch :=
  (qPaint ι β).probe () (realEquiv x)

lemma qTest_nonneg (x : QCol ι) : 0 ≤ qTest β x :=
  (qPaint ι β).probe_nonneg _ _

lemma continuous_qTest : Continuous (qTest (ι := ι) β) :=
  ((qPaint ι β).continuous_probe ()).comp realEquiv.toLinearMap.continuous_of_finiteDimensional

section
variable [DecidableEq ι] (i j : ι) (u v : Fin 4)

private def qPin : QCol ι := ofFun fun k => if k = i then qb u else 0

omit [Fintype ι] in
private lemma qPin_eq (k) : qPin i u k () = if k = i then qb u else 0 := rfl

private lemma peg_eq : (qPaint ι β).peg ⟨(), i, u⟩ = qTest β (qPin i u) := by
  rw [qTest, Paint.peg, Paint.pin_eq]
  congr 1
  refine funext fun ⟨k,l⟩ => ?_
  rw [Pi.single_apply, realEquiv_apply, qPin_eq]
  by_cases h : k = i
  · simp [h, orthonormal_iff_ite.mp qb.orthonormal]
  · simp [h]

omit [Fintype ι] in
private lemma rankOne_qPin : rankOne (qPin i u) = rankOne (QCol.e i) := by
  ext k l : 2
  by_cases h : l = i <;> simp [h, Quaternion.normSq_eq_norm_mul_self, rankOne_apply, qPin_eq, Quaternion.self_mul_star, qb.orthonormal.norm_eq_one]

private lemma norm_mix_qPin (A : QHerm ι) :
    ‖A.mix (qPin i u) (qPin j v)‖ = ‖A i j‖ := by
  rw [mix_eq_sum, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp [qPin_eq, norm_mul, qb.orthonormal.norm_eq_one]
  · intros k _ h; simp [qPin_eq, h]
  · simp
  · intros k _ h; simp [qPin_eq, h]
  · simp

lemma QHerm.wash_peg : wash ((qPaint ι β).peg ⟨(), i, u⟩) = rankOne (QCol.e i) := by
  rw [peg_eq, qTest, wash_probe, LinearEquiv.symm_apply_apply, rankOne_qPin]

lemma Biform.asEuler_peg (e : BSD.Biform ι) :
    e.asEuler β ((qPaint ι β).peg ⟨(), i, u⟩) ((qPaint ι β).peg ⟨(), j, v⟩) =
      e (rankOne (QCol.e i)) (rankOne (QCol.e j)) := by
  rw [asEuler_apply, wash_peg, wash_peg]

end

namespace QDegree

variable {L : Type*} [RankLat L] (D : QDegree ι L)

lemma view_real_qTest (x) : (D.real β).view (qTest β x) = D.probe x := by
  rw [qTest, view_real_probe, LinearEquiv.symm_apply_apply]

lemma view_real_peg [DecidableEq ι] (i u) :
    (D.real β).view ((qPaint ι β).peg ⟨(), i, u⟩) = D.probe (QCol.e i) := by
  rw [D.view_real ((qPaint ι β).peg_nonneg _), probe]
  congr 1
  exact wash_peg ..

lemma cellMean_rebase (M : Matrix ι κ ℍ) (g : Grading L) (i) :
    (D.rebase M).cellMean g i = (D.cellMean g i).cong Mᴴ := by
  rw [cellMean, cellMean, cong_smul, cong_sub, d_rebase, d_rebase]

/-- The bonus Euler inequality at one grading. -/
def Lifted (e : BSD.Biform ι) {g : Grading L} (hg : D.GradingRegular g) : Prop :=
  ∃ e', ((D.real β).graded hg).EI e' ∧ ∀ x y,
    e' (qTest β x) (qTest β y) = e (rankOne x) (rankOne y) +
      β.val * ∑ i, total (g.Cell i) *
        (‖(D.cellMean g i).mix x y‖^2 - ((D.cellMean g i).mix x y).re^2)

variable {D β} {g : Grading L} {e : BSD.Biform ι} {hg : D.GradingRegular g}

lemma BonusEI.lifted (h : D.BonusEI β e) (hu : ((D.real β).graded hg).Usable) :
    D.Lifted β e hg :=
  h.graded g hg hu

set_option backward.isDefEq.respectTransparency false in
lemma Lifted.rebase (h : D.Lifted β e hg) (M : Matrix ι κ ℍ) :
    (D.rebase M).Lifted β (e.rebase M) hg := by
  obtain ⟨e',he,eq⟩ := h
  refine ⟨rebaseEuler e' M.qreal, ?_, fun x y => ?_⟩
  · simp only [real_rebase]
    rw [← MatrixDegree.rebase_graded]
    exact he.rebase _
  · simp only [cellMean_rebase, mix_cong, Matrix.conjTranspose_conjTranspose,
      Biform.rebase_rankOne]
    rw [qTest, qTest, rebaseEuler_probe, ← realEquiv_mul, ← realEquiv_mul]
    exact eq _ _

/-- Cellwise price change (including the bonus on the original means). -/
def offset (β : ℝ) (m s : QHerm ι) (x y : QCol ι) : ℝ :=
  ((m-s).eval x * (m-s).eval y - β * ((m-s).mix x y).re^2) -
  (m.eval x * m.eval y - β * ‖m.mix x y‖^2)

lemma offset_self (β : ℝ) (m s : QHerm ι) (x : QCol ι) :
    offset β m s x x = (1-β) * ((m.eval x - s.eval x)^2 - m.eval x^2) := by
  rw [offset, mix_self, mix_self, eval_sub, Quaternion.re_coe, Quaternion.norm_coe, Real.norm_eq_abs,
      sq_abs]
  ring

variable (D β)

/-- Grading realification followed by subtraction on each cell. -/
abbrev adjusted {g : Grading L} (hg : D.GradingRegular g) (s : g.I → QHerm ι) :=
  MatrixDegree.pi fun i => ((D.real β).cell hg i).shift (-dye β (s i))

/-- Formula for the adjusted Euler on probe pairs. -/
def OffsetFormula (g : Grading L) (e : BSD.Biform ι) (s : g.I → QHerm ι)
    (e' : (qPaint ι β).Euler) : Prop :=
  ∀ x y, e' (qTest β x) (qTest β y) =
    e (rankOne x) (rankOne y) + ∑ i, total (g.Cell i) * offset β (D.cellMean g i) (s i) x y

variable {D β}

set_option backward.isDefEq.respectTransparency false in
/-- Adjust a lifted grading using the bonus. -/
lemma Lifted.adjusted [GradeTheory] {L : Type 1} [RankLat L]
    {D : QDegree ι L} {g : Grading L} {hg : D.GradingRegular g}
    (h : D.Lifted β e hg) (s : g.I → QHerm ι) :
    ∃ e', (D.adjusted β hg s).EI e' ∧ D.OffsetFormula β g e s e' := by
  obtain ⟨_,he,eq⟩ := h
  refine ⟨_, he.pi_shift _, fun x y => ?_⟩
  rw [Paints.Biform.add_apply, eq, Paints.Biform.sum_apply, Finset.mul_sum, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Paints.Biform.smul_apply, Paints.Biform.sub_apply, MatrixDegree.mean_cell,
    cellMean_real, ← sub_eq_add_neg, ← map_sub, qTest, Paint.price_probe, probe_dot_dye, mix_dot_dye]
  rw [offset]
  cash only

private lemma sq_re_le (q : ℍ) : q.re^2 ≤ ‖q‖^2 := by
  rw [pow_two ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)

private lemma sq_im (q : ℍ) : ‖q - q.re‖^2 = ‖q‖^2 - q.re^2 := by
  simp only [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp
  ring

private lemma eval_pin [DecidableEq ι] (A : QHerm ι) (i u) :
    A.eval (qPin i u) = re A i i := by
  rw [← inner_rankOne, rankOne_qPin, inner_rankOne, eval_e]
  rfl

private lemma offset_pin [DecidableEq ι]
    (β : Set.Ioc (0:ℝ) 1) (m s : QHerm ι) (hs : s = ofReal (re m)) (i j u v) :
    -(re s i i * re s j j - β.val * re s i j ^ 2) ≤
      offset β m s (qPin i u) (qPin j v) := by
  have h := sq_re_le ((m-s).mix (qPin i u) (qPin j v))
  have hr : re s = re m := hs ▸ re_ofReal _
  have he : (m-s) i j = m i j - (m i j).re := by rw [hs]; rfl
  rw [norm_mix_qPin, he, sq_im, ← re_apply] at h
  rw [offset, norm_mix_qPin]
  rw [eval_sub, eval_sub]
  simp only [eval_pin, hr, sub_self]
  cash only [mul_le_mul_of_nonneg_left h β.property.1.le]

lemma OffsetFormula.lower [DecidableEq ι]
    {s e'} (h : D.OffsetFormula β g e s e')
    (hs : ∀ a, 0 < total (g.Cell a) → s a = ofReal (re (D.cellMean g a)))
    (i j u v) :
    e (rankOne (QCol.e i)) (rankOne (QCol.e j)) -
      (∑ a, total (g.Cell a) *
        (re (s a) i i * re (s a) j j - β.val * re (s a) i j ^ 2)) ≤
    e' ((qPaint ι β).peg ⟨(), i, u⟩) ((qPaint ι β).peg ⟨(), j, v⟩) := by
  rw [peg_eq, peg_eq, h, rankOne_qPin, rankOne_qPin, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun a _ => ?_)
  rw [← mul_neg]
  obtain he | hp := (total_nonneg (g.Cell a)).eq_or_lt
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (offset_pin β _ _ (hs a hp) ..) hp.le

end QDegree
end OAI.NumberTheory.BSD
