module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Real
public import OAI.NumberTheory.BSD.RADCOM.HMat.Euler
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Unary

/-!
# Realification of degree forms and Euler forms

Interprets quaternionic degrees and tests in the energy formalism at a single β.
For a probe conversion matrix `A`, the adjoint pair is `Beta.qReal` on degrees
and `Beta.qLift` on tests; `Beta.qForm` converts Euler forms.
Realification for canonical coordinates `A := QMat.split ι` gives
`Beta.realify` on degrees, `Beta.ease` on tests, `Beta.qe` on Euler forms.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Beta
open scoped RealInnerProductSpace
open Energy

variable (β : Beta) {ι κ R S : Type} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]

/-- Map on degrees, characterized by its quadratic form evaluating on `A.vec`. -/
def qReal (A : QMat ι R) : HMat ι →L[ℝ] β.Form R :=
  let qpull : HMat ι →L[ℝ] HMat R := {
    toFun g := g.pull A
    map_add' _ _ := HMat.ext (by simp [QMat.mul_add, QMat.add_mul])
    map_smul' _ _ := HMat.ext (by simp)
    cont := by fun_prop
  }
  β.form.toLinearMap.toContinuousLinearMap.comp (HMat.real.comp qpull)

/-- Map on tests. -/
def qLift (A : QMat ι R) : β.Form R →L[ℝ] HMat ι :=
  (QEuler.pushAux A).comp (SymMat.toHMat.comp β.form.symm.toLinearMap.toContinuousLinearMap)

/-- Map on Euler forms. -/
def qForm (A : QMat ι R) : QEuler ι →ₗ[ℝ] β.Euler R where
  toFun e := e.bilinearComp (β.qLift A) (β.qLift A)
  map_add' _ _ := Euler.ext fun _ _ => rfl
  map_smul' _ _ := Euler.ext fun _ _ => rfl

theorem qReal_apply (A : QMat ι R) (g : HMat ι) (i : β.blocks) :
    β.qReal A g i = HMat.real (g.pull A) := rfl

theorem qLift_apply (A : QMat ι R) (X : β.Form R) :
    β.qLift A X = (SymMat.toHMat (X ())).push A := rfl

theorem qForm_apply (A : QMat ι R) (e : QEuler ι) (X Y : β.Form R) :
    β.qForm A e X Y = e (β.qLift A X) (β.qLift A Y) := rfl

theorem qReal_dot (A : QMat ι R) (g : HMat ι) (X : β.Form R) :
    (β.qReal A g).dot X = ⟪g, β.qLift A X⟫ := by
  rw [Energy.Form.dot_block, qReal_apply, qLift_apply, ← HMat.inner_toHMat,
      HMat.inner_eq_tr, HMat.inner_eq_tr, HMat.mat_pull, HMat.mat_push]
  simp only [QMat.mul_assoc]
  rw [QMat.tr_mul_comm]
  simp only [QMat.mul_assoc]

@[simp] theorem qLift_sq (A : QMat ι R) (x : R → ℝ) :
    β.qLift A (β.sq x) = (A.vec x).cov := by
  rw [qLift_apply, sq_apply, SymMat.toHMat_sq, QMat.vec_def]
  exact HMat.ext (by simp [QMat.mul_assoc])

theorem qReal_quad (A : QMat ι R) (g : HMat ι) (x : R → ℝ) :
    (β.qReal A g).quad x = g.quad (A.vec x) := by
  rw [← dot_sq, qReal_dot, qLift_sq, HMat.inner_eq_tr, HMat.mat_cov, ← QMat.mul_assoc,
      QMat.tr_mul_comm, HMat.quad, QMat.mul_assoc]

theorem qForm_sq (A : QMat ι R) (e : QEuler ι) (x y : R → ℝ) :
    β.qForm A e (β.sq x) (β.sq y) = e (A.vec x).cov (A.vec y).cov := by
  rw [qForm_apply, qLift_sq, qLift_sq]

theorem qForm_symm (A : QMat ι R) {e : QEuler ι} (he : e.IsSymm) :
    (β.qForm A e).IsSymm := fun _ _ => he _ _

theorem qReal_monotone (A : QMat ι R) : Monotone (β.qReal A) := by
  intro g h hgh
  rw [Energy.Form.le_iff_quad]
  intro x
  rw [qReal_quad, qReal_quad]
  exact HMat.quad_le hgh _

theorem qLift_monotone (A : QMat ι R) : Monotone (β.qLift A) := by
  intro X Y hXY
  rw [qLift_apply, qLift_apply, HMat.le_iff]
  have hh := SymMat.monotone_toHMat (Energy.Form.le_iff.mp hXY ())
  intro x
  simpa only [HMat.quad, HMat.mat_push, QMat.adj_mul, QMat.adj_adj, QMat.mul_assoc]
    using HMat.quad_le hh (A.adj * x)

theorem qReal_pull (A : QMat ι κ) (B : QMat κ R) (g : HMat ι) :
    β.qReal B (g.pull A) = β.qReal (A * B) g := by
  apply Energy.Form.ext_quad
  intro x
  simp only [qReal_quad, QMat.mul_vec, HMat.quad, HMat.mat_pull, QMat.adj_mul, QMat.mul_assoc]

theorem push_qLift (A : QMat ι κ) (B : QMat κ R) (X : β.Form R) :
    (β.qLift B X).push A = β.qLift (A * B) X := by
  rw [qLift_apply, qLift_apply]
  exact HMat.ext (by simp [QMat.mul_assoc])

theorem qForm_pull (A : QMat ι κ) (B : QMat κ R) (e : QEuler ι) :
    β.qForm B (QEuler.pull A e) = β.qForm (A * B) e := by
  refine Energy.Euler.ext fun X Y => ?_
  rw [qForm_apply, qForm_apply, QEuler.pull_apply, push_qLift, push_qLift]

theorem pull_qReal (A : QMat ι R) (B : QMat ι S) (t : β.Subst R S)
    (h : ∀ x, A.vec (t.act x) = B.vec x) (g : HMat ι) :
    t.pull (β.qReal A g) = β.qReal B g := by
  apply Energy.Form.ext_quad
  intro x
  rw [Energy.Subst.quad_pull, qReal_quad, qReal_quad, h]

theorem qLift_push (A : QMat ι R) (B : QMat ι S) (t : β.Subst R S)
    (h : ∀ x, A.vec (t.act x) = B.vec x) (X : β.Form S) :
    β.qLift A (t.push X) = β.qLift B X := by
  apply ext_inner_left ℝ
  intro g
  rw [← qReal_dot, ← qReal_dot, Energy.Form.dot_comm, ← Energy.Subst.dot_pull,
      pull_qReal β A B t h, Energy.Form.dot_comm]

theorem euler_qForm (A : QMat ι R) (B : QMat ι S) (t : β.Subst R S)
    (h : ∀ x, A.vec (t.act x) = B.vec x) (e : QEuler ι) :
    t.euler (β.qForm A e) = β.qForm B e := by
  refine Energy.Euler.ext fun X Y => ?_
  rw [Energy.Subst.euler_apply, qForm_apply, qForm_apply,
      qLift_push β A B t h, qLift_push β A B t h]

variable [Fintype ι] [DecidableEq ι]

def realify : HMat ι →L[ℝ] β.Form (ι × Fin 4) := β.qReal (QMat.split ι)

def ease : β.Form (ι × Fin 4) →L[ℝ] HMat ι := β.qLift (QMat.split ι)

def qe : QEuler ι →ₗ[ℝ] β.Euler (ι × Fin 4) := β.qForm (QMat.split ι)

theorem realify_dot (g : HMat ι) (X : β.Form (ι × Fin 4)) :
    (β.realify g).dot X = ⟪g, β.ease X⟫ := qReal_dot β _ g X

theorem dot_realify (X : β.Form (ι × Fin 4)) (g : HMat ι) :
    X.dot (β.realify g) = ⟪g, β.ease X⟫ := by
  rw [Energy.Form.dot_comm, realify_dot]

@[simp] theorem ease_sq (x : ι × Fin 4 → ℝ) :
    β.ease (β.sq x) = ((QMat.split ι).vec x).cov := qLift_sq β _ x

theorem realify_quad (g : HMat ι) (x : ι × Fin 4 → ℝ) :
    (β.realify g).quad x = g.quad ((QMat.split ι).vec x) := qReal_quad β _ g x

@[simp] theorem realify_quad_coord (g : HMat ι) (x : QCol ι) :
    (β.realify g).quad (QMat.coord x) = g.quad x := by rw [realify_quad, QMat.split_vec_coord]

theorem qe_apply (e : QEuler ι) (X Y : β.Form (ι × Fin 4)) :
    β.qe e X Y = e (β.ease X) (β.ease Y) := rfl

theorem qe_sq (e : QEuler ι) (x y : ι × Fin 4 → ℝ) :
    β.qe e (β.sq x) (β.sq y) = e ((QMat.split ι).vec x).cov ((QMat.split ι).vec y).cov :=
  qForm_sq β _ e x y

theorem qe_symm {e : QEuler ι} (he : e.IsSymm) : (β.qe e).IsSymm := qForm_symm β _ he

@[simp] theorem realify_le (g h : HMat ι) : β.realify g ≤ β.realify h ↔ g ≤ h := by
  simp only [Energy.Form.le_iff_quad, realify_quad, HMat.le_iff, QMat.split_vec_surjective.forall]

@[simp] theorem realify_nonneg (g : HMat ι) : 0 ≤ β.realify g ↔ 0 ≤ g := by
  rw [← map_zero β.realify, realify_le]

theorem realify_injective : Function.Injective (β.realify (ι := ι)) := by
  intro g h hgh
  rw [le_antisymm_iff, ← β.realify_le g h, ← β.realify_le h g, hgh]; exact ⟨le_rfl, le_rfl⟩

theorem ease_monotone : Monotone (β.ease (ι := ι)) := β.qLift_monotone _

theorem ease_nonneg {X : β.Form (ι × Fin 4)} (h : 0 ≤ X) : 0 ≤ β.ease X := by
  simpa using β.ease_monotone h

@[simp] theorem realify_pd (g : HMat ι) : (β.realify g).PD ↔ g.PosDef := by
  rw [Energy.Form.pd_iff_quad]
  constructor
  · intro h x hx
    rw [← β.realify_quad_coord]
    exact h _ (fun he => hx (by rw [← QMat.split_vec_coord x, he, map_zero]))
  · intro h x hx
    rw [realify_quad]
    exact h ((map_ne_zero_iff _ QMat.split_vec_injective).mpr hx)

@[simp] theorem realify_one : β.realify (1 : HMat ι) = 1 := by
  apply Energy.Form.ext_quad
  intro x
  rw [realify_quad, HMat.quad_eq_inner, HMat.mat_one, QMat.one_mul,
      QMat.inner_split_vec_split_vec, Energy.Form.quad, Energy.Form.bilin_eq,
      Energy.Form.one_apply, SymMat.ev_one]

theorem ease_one : β.ease (1 : β.Form (ι × Fin 4)) = (4 : ℝ) • (1 : HMat ι) := by
  rw [ease, qLift_apply, Energy.Form.one_apply, SymMat.toHMat_one]
  exact HMat.ext (by simp [QMat.split_mul_adj])

theorem pull_realify (B : QMat ι R) (t : β.Subst (ι × Fin 4) R)
    (h : ∀ x, (QMat.split ι).vec (t.act x) = B.vec x) (g : HMat ι) :
    t.pull (β.realify g) = β.qReal B g := β.pull_qReal _ _ _ h _

theorem ease_push (B : QMat ι R) (t : β.Subst (ι × Fin 4) R)
    (h : ∀ x, (QMat.split ι).vec (t.act x) = B.vec x) (X : β.Form R) :
    β.ease (t.push X) = β.qLift B X := β.qLift_push _ _ _ h _

theorem euler_qe (B : QMat ι R) (t : β.Subst (ι × Fin 4) R)
    (h : ∀ x, (QMat.split ι).vec (t.act x) = B.vec x) (e : QEuler ι) :
    t.euler (β.qe e) = β.qForm B e := β.euler_qForm _ _ _ h _

def fromQ (A : QMat ι R) : β.Subst (ι × Fin 4) R :=
  Energy.Subst.ofLinear β (QMat.coord.comp A.vec)

theorem fromQ_act (A : QMat ι R) (x : R → ℝ) :
    (β.fromQ A).act x = QMat.coord (A.vec x) := by
  rw [fromQ, Energy.Subst.act_ofLinear]; rfl

@[simp] theorem split_fromQ (A : QMat ι R) (x : R → ℝ) :
    (QMat.split ι).vec ((β.fromQ A).act x) = A.vec x := by
  rw [fromQ_act, QMat.split_vec_coord]

def realSubst (A : QMat ι R) : β.Subst (ι × Fin 4) (R × Fin 4) := β.fromQ (A * QMat.split R)

theorem realSubst_act (A : QMat ι R) (x : R × Fin 4 → ℝ) :
    (β.realSubst A).act x = QMat.coord (A * (QMat.split R).vec x) := by
  rw [realSubst, fromQ_act, QMat.mul_vec]

@[simp] theorem split_realSubst (A : QMat ι R) (x : R × Fin 4 → ℝ) :
    (QMat.split ι).vec ((β.realSubst A).act x) = A * (QMat.split R).vec x := by
  rw [realSubst_act, QMat.split_vec_coord]

theorem realSubst_pull (A : QMat ι R) (g : HMat ι) :
    (β.realSubst A).pull (β.realify g) = β.realify (g.pull A) := by
  rw [realSubst, pull_realify β _ _ (β.split_fromQ _), realify, qReal_pull]

theorem realSubst_push (A : QMat ι R) (X : β.Form (R × Fin 4)) :
    β.ease ((β.realSubst A).push X) = (β.ease X).push A := by
  rw [realSubst, ease_push β _ _ (β.split_fromQ _), ease, push_qLift]

theorem realSubst_euler (A : QMat ι R) (e : QEuler ι) :
    (β.realSubst A).euler (β.qe e) = β.qe (QEuler.pull A e) := by
  rw [realSubst, euler_qe β _ _ (β.split_fromQ _), qe, qForm_pull]

end OAI.NumberTheory.BSD.RADCOM.Beta
