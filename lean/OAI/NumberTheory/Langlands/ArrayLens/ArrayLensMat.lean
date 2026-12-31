module

public import OAI.NumberTheory.Langlands.ArrayLens
public import OAI.NumberTheory.Langlands.MatIso.MatIsoOps

/-!
# Matrices through a lens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArrayLens

open MatIso

variable {I J K : Type*} [Finite I] [Finite J] [Finite K]

private theorem pull_mul (g h : MatIso I I) (e : J ≃ I) :
    (g * h).pull e e = g.pull e e * h.pull e e := by
  simp only [mul_def, pull_eq, ofEquiv_symm, MatIso.trans_assoc]
  rw [← MatIso.trans_assoc (MatIso.ofEquiv e).symm, symm_trans_cancel, refl_trans]

def mat (p : ArrayLens I J) : MatIso I I →* MatIso J J where
  toFun g := ((1 : MatIso p.Rest p.Rest).kronecker g).pull p.cut p.cut
  map_one' := by simp [one_def, pull_eq, ofEquiv_symm]
  map_mul' g h := by rw [← pull_mul, ← mul_kronecker_mul, one_mul]

variable (p : ArrayLens I J)

private theorem mat_aux (g : MatIso I I) (e : J ≃ K × I) (j k : J) [DecidableEq J] :
    (((1 : MatIso K K).kronecker g).pull e e).mat j k =
      if j = (split e).put k ((split e).get j) then
        g.mat ((split e).get j) ((split e).get k) else 0 := by
  classical
  simp [mat_one, Matrix.one_apply, Equiv.eq_symm_apply, Prod.ext_iff]

theorem mat_apply (g : MatIso I I) (j k : J) [DecidableEq J] :
    (p.mat g).mat j k =
      if j = p.put k (p.get j) then g.mat (p.get j) (p.get k) else 0 :=
  mat_aux g p.cut j k

theorem mat_split (e : J ≃ K × I) (g : MatIso I I) :
    (split e).mat g = ((1 : MatIso K K).kronecker g).pull e e := by
  classical
  ext
  rw [mat_apply, mat_aux]

theorem mat_trans (q : ArrayLens J K) (g : MatIso I I) :
    (p.trans q).mat g = q.mat (p.mat g) := by
  classical
  ext j k
  rw [mat_apply, mat_apply, mat_apply, ← ite_and, trans_put, trans_get]
  congr 1
  · refine propext ⟨?_, ?_⟩
    · intro h
      have t := congrArg q.get h
      rw [get_put] at t
      exact ⟨(h.trans (congrArg (q.put k) t.symm)), t⟩
    · rintro ⟨a, b⟩
      rw [← b]
      exact a

@[simp] theorem mat_whole (g : MatIso I I) : (whole I).mat g = g := by
  classical
  ext; simp [mat_apply]

theorem mat_ofEquiv (e : I ≃ J) (g : MatIso I I) :
    (ofEquiv e).mat g = g.pull e.symm e.symm := by
  classical
  ext; simp [mat_apply]

theorem mat_left (g : MatIso I I) :
    (left I J).mat g = g.kronecker (1 : MatIso J J) := by
  classical
  ext ⟨_,_⟩ ⟨_,_⟩
  simp [mat_apply, mat_one, Matrix.one_apply]

theorem mat_right (g : MatIso J J) :
    (right I J).mat g = (1 : MatIso I I).kronecker g := by
  classical
  ext ⟨_,_⟩ ⟨_,_⟩
  simp [mat_apply, mat_one, Matrix.one_apply]

theorem mul_lr (g : MatIso I I) (h : MatIso J J) :
    (left I J).mat g * (right I J).mat h = g.kronecker h := by
  rw [mat_left, mat_right, ← mul_kronecker_mul, mul_one, one_mul]

theorem Apart.commute {p : ArrayLens I K} {q : ArrayLens J K} (h : p.Apart q)
    (x : MatIso I I) (y : MatIso J J) : Commute (p.mat x) (q.mat y) := by
  have c : Commute ((left I J).mat x) ((right I J).mat y) := by
    rw [Commute, SemiconjBy, mul_lr, mat_left, mat_right, ← mul_kronecker_mul,
      mul_one, one_mul]
  have := c.map h.pair.mat
  rwa [← mat_trans, ← mat_trans, h.left_pair, h.right_pair] at this

theorem mat_prod {A : Type*} [Finite A] (q : ArrayLens K A)
    (x : MatIso I I) (y : MatIso K K) :
    (p.prod q).mat (x.kronecker y) = (p.mat x).kronecker (q.mat y) := by
  rw [← mul_lr, map_mul, ← mat_trans, ← mat_trans, left_prod, right_prod,
    mat_trans, mat_trans, mul_lr]

omit [Finite I] [Finite J] in
@[simps]
def perm (e : Equiv.Perm I) : Equiv.Perm J where
  toFun j := p.put j (e (p.get j))
  invFun j := p.put j (e.symm (p.get j))
  left_inv _ := by simp
  right_inv _ := by simp

theorem mat_perm (e : Equiv.Perm I) :
    p.mat (MatIso.ofEquiv e) = MatIso.ofEquiv (p.perm e) := by
  classical
  ext j k
  rw [mat_apply, mat_ofEquiv_apply, mat_ofEquiv_apply, ← ite_and, perm_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨a, b⟩; rw [← b]; exact a
  · intro h; rw [h]; simp

end OAI.NumberTheory.Langlands.ArrayLens
