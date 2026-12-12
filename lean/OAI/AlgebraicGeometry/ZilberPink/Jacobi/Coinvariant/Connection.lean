module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.BoundaryValue
public import OAI.AlgebraicGeometry.ZilberPink.AG.Matrix

/-!
# Morphisms and connection coefficients of the recipe
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology
open scoped Matrix.Norms.Operator

variable {n : Type} [Fintype n] [DecidableEq n]
variable {m : Type} [Fintype m] [DecidableEq m]
open AG

omit [Fintype n] in
lemma paddle_shift {g : n → ℤ} {D : Matrix n n ℂ} {i} (h : ShiftGE g g i D) :
    ShiftGE (tone g) (tone g) i (paddle D D) := by
  intro a b hij
  unfold tone at hij
  rw [paddle, Matrix.sub_apply, kroneckerMap_apply, kroneckerMap_apply, transpose_apply]
  apply sub_eq_zero.mpr
  apply Eq.trans (b:=0)
  · rw [Matrix.one_apply]
    split
    · rename_i e
      rw [e] at hij
      rw [h (by omega),mul_zero]
    · rw [zero_mul]
  · rw [Matrix.one_apply]
    split
    · rename_i e
      rw [e] at hij
      rw [h (by omega),zero_mul]
    · rw [mul_zero]

namespace Cut
variable (k : Cut (n × n) m)

lemma echo_shift {g : n → ℤ} {A D} {i}
    (ok : k.Open (tone g) (twin A)) (h : ShiftGE g g i D) :
    ShiftGE (tone g ∘ k.f) (tone g ∘ k.f) i (k.echo A D) := by
  simpa only [echo,out,incl,zero_add,add_zero] using
    (ok.shift.mul (paddle_shift h)).mul (pluck_filtered (tone g) k.f)

def ringOut (k : Cut (n × n) m) (A : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun := k.echo A
  map_add' D E := by
    unfold echo paddle
    rw [transpose_add,add_kronecker,kronecker_add,add_sub_add_comm,
      Matrix.mul_add,Matrix.add_mul]
  map_smul' z D := by
    rw [echo,paddle_smul,Matrix.mul_smul,Matrix.smul_mul]; rfl

lemma echo_sum {ι : Type} [Fintype ι] (A) (w : ι → ℂ) (D : ι → Matrix n n ℂ) :
    k.echo A (∑ i, w i • D i) = ∑ i, w i • k.echo A (D i) := by
  change k.ringOut A _ = _
  simp only [map_sum,map_smul]
  rfl

end Cut

variable {X : Type} [Var X] [QForm X]

lemma qm_inverse {F : X → Matrix n n ℂ} (h : QMorph F) (u : ∀ x, IsUnit (F x)) :
    QMorph (fun x => (F x)⁻¹) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  apply QMorph.matrix_smul (h.det.inv fun x => ((isUnit_iff_isUnit_det _).mp (u x)).ne_zero)
  refine qmorph_matrix_iff.mpr fun i j => ?_
  simp_rw [adjugate_apply]

  apply QMorph.det
  refine qmorph_matrix_iff.mpr fun a b => ?_
  by_cases ha : a = j
  · simp_rw [ha,updateRow_self,Pi.single_apply]
    by_cases hb : b = i
    · simp_rw [ite_eq_left hb]; exact .one
    · simp_rw [ite_eq_right hb]; exact .zero
  simp_rw [updateRow_ne ha]
  exact h.entry a b

lemma qm_one : QMorph (fun _ : X => (1 : Matrix n n ℂ)) := by
  refine qmorph_matrix_iff.mpr fun i j => ?_
  by_cases e : i = j
  · simp_rw [Matrix.one_apply, ite_eq_left e]; exact .one
  · simp_rw [Matrix.one_apply, ite_eq_right e]; exact .zero

omit [DecidableEq m] in
lemma qm_pluck (f : m → n) : QMorph (fun _ : X => pluck ℂ f) :=
  qmorph_matrix_iff.mpr fun i j => qm_one.entry i (f j)

lemma qm_paddle {F G : X → Matrix n n ℂ} (h : QMorph F) (g : QMorph G) :
    QMorph (fun x => paddle (F x) (G x)) :=
  qmorph_matrix_iff.mpr fun i j =>
    ((qm_one.entry i.1 j.1).mul (h.entry i.2 j.2)).sub
      ((g.entry j.1 i.1).mul (qm_one.entry i.2 j.2))

lemma qm_twin {F : X → Matrix n n ℂ} (h : QMorph F) :
    QMorph (fun x => twin (F x)) :=
  qm_paddle h (QMorph.matrix_smul (.const_qbar ⟨_,ofNat_mem qbar _⟩) h)

lemma Cut.qm_gate (k : Cut n m) {F : X → Matrix n n ℂ} (h : QMorph F) :
    QMorph (fun x => k.gate (F x)) := by
  apply QMorph.matrix_add (h.matrix_mul _) ((qm_pluck k.f).matrix_mul _)
  · exact qmorph_matrix_iff.mpr fun i j => (qm_pluck k.tests).entry (.inl i) j
  · exact qmorph_matrix_iff.mpr fun i j => (qm_pluck k.tests).entry (.inr i) j

variable (k : Cut (n × n) m)
    {A : X → Matrix n n ℂ} (h : QMorph A)
    (u : ∀ x, IsUnit (k.gate (twin (A x))))
include h u

lemma Cut.qm_out : QMorph (fun x => k.out (A x)) := by
  unfold out proj
  refine QMorph.matrix_mul ?_ (qm_inverse (k.qm_gate (qm_twin h)) u)
  exact qmorph_matrix_iff.mpr fun i j => (qm_pluck k.tests).entry (.inr i) j

lemma Cut.qm_echo {D : X → Matrix n n ℂ} (g : QMorph D) :
    QMorph (fun x => k.echo (A x) (D x)) :=
  ((k.qm_out h u).matrix_mul (qm_paddle g g)).matrix_mul (qm_pluck k.f)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
