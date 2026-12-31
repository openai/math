module

public import OAI.NumberTheory.Langlands.AG.Affine
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
public import OAI.NumberTheory.Langlands.AG.InvSystem.AffineLimitDefs
public import OAI.NumberTheory.Langlands.AG.QcqsMap

/-! # The root tower as an affine limit -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable (X : Space k)

set_option backward.isDefEq.respectTransparency.types false in
private lemma rootEquiv : PerfectEquiv p (X.rootProjHom p) :=
  fun A _ => Function.bijective_iff_has_inverse.mpr
    ⟨X.map (inv (rootProj p A)),
      fun _ => (X.map_comp (rootProj p A) (inv (rootProj p A)) _).symm.trans (by simp),
      fun _ => (X.map_comp (inv (rootProj p A)) (rootProj p A) _).symm.trans (by simp)⟩

lemma PerfectEquiv.π (n : ℕ) : PerfectEquiv p (perfection.π p X n) := by
  induction n with
  | zero => exact PerfectEquiv.proj p X
  | succ n ih =>
    rw [← perfection.π_step] at ih
    exact ih.of_comp_right (rootEquiv p _)

variable [TargetLocal (k := k) Affine]

lemma affine_rootProjHom [IsScheme X] : Affine (X.rootProjHom p) := by
  refine TargetLocal.of_chart Affine (relZariski _) ?_
  intro A x hx
  have h1 : IsAffine ((Spec A).baseChange (rootTwist p)) := (IsAffine.spec _).rootStage p 1
  exact BaseStable.factor Affine (OpenImm.rootProj p hx) (h1.affine (.spec _) _)
    (pb.isPullback ..) _ (Category.id_comp _)

variable [QcqsScheme X]

lemma QcqsScheme.rootStage (n : ℕ) : QcqsScheme (X.rootStage p n) := by
  induction n with
  | zero => assumption
  | succ n ih => exact (affine_rootProjHom p (X.rootStage p n)).qcqsMap.scheme

lemma Space.perfection.isAffineLimit : (X.rootSystem p).IsAffineLimit (π p X) where
  toIsLimit := isLimit p X
  stage := QcqsScheme.rootStage p X
  transition {i j} hij := by
    change Affine (X.rootMap p hij)
    induction hij with
    | refl => rw [rootMap_refl]; exact Affine.of_isIso _
    | @step n h ih =>
      have := QcqsScheme.rootStage p X n
      rw [rootMap_step _ _ h]
      exact (affine_rootProjHom p (X.rootStage p n)).comp ih

end OAI.NumberTheory.Langlands.AG
