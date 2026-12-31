module

public import OAI.NumberTheory.Langlands.AG.Space

/-! # Universal property of perfection -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {A : CommAlgCat.{0} k} {X Y Z : Space k}

instance rootProjHom_isIso [IsPerfect p X] : IsIso (X.rootProjHom p) :=
  (isIso_iff_bijective _).mpr (IsPerfect.bijective (X := X))

/-- Factor a map from a perfect space through relative Frobenius. -/
def rootLift [IsPerfect p Y] (f : Y ⟶ X) : Y ⟶ X.baseChange (rootTwist p) :=
  inv (Y.rootProjHom p) ≫ f.baseChange _

lemma rootLift_proj [IsPerfect p Y] (f : Y ⟶ X) :
    rootLift p f ≫ X.rootProjHom p = f := by
  rw [rootLift, Category.assoc, IsIso.inv_comp_eq]
  exact hom_ext fun _ _ ↦ (f.naturality _ _).symm

lemma lift_rootProj [IsPerfect p Y] (f : Y ⟶ X.baseChange (rootTwist p)) :
    rootLift p (f ≫ X.rootProjHom p) = f := by
  rw [rootLift, IsIso.inv_comp_eq]
  exact hom_ext fun _ _ ↦ (f.naturality (rootProj p _) _).symm

/-- Lift stage by stage. -/
def rootLiftStage [IsPerfect p Y] (f : Y ⟶ X) :
    ∀ n, Y ⟶ X.rootStage p n
  | 0 => f
  | n+1 => rootLift p (rootLiftStage f n)

namespace perfection

/-- Lift through perfection. -/
def homLift [IsPerfect p Y] (f : Y ⟶ X) : Y ⟶ X.perfection p :=
  lift p (rootLiftStage p f) (fun n ↦ rootLift_proj p (rootLiftStage p f n))

@[reassoc (attr := simp)]
lemma homLift_proj [IsPerfect p Y] (f : Y ⟶ X) :
    homLift p f ≫ proj p X = f := rfl

@[reassoc]
lemma π_step (n : ℕ) :
    π p X (n+1) ≫ X.rootStep p n = π p X n :=
  hom_ext fun _ x ↦ x.step n

lemma hom_ext [IsPerfect p Y] {f g : Y ⟶ X.perfection p}
    (h : f ≫ proj p X = g ≫ proj p X) : f = g := by
  have h' (n : ℕ) : f ≫ π p X n = g ≫ π p X n := by
    induction n with
    | zero => exact h
    | succ n ih =>
      have e : (f ≫ π p X (n+1)) ≫ X.rootStep p n =
          (g ≫ π p X (n+1)) ≫ X.rootStep p n := by rw [Category.assoc, Category.assoc, π_step, ih]
      exact (lift_rootProj p _).symm.trans ((congrArg (rootLift p) e).trans (lift_rootProj p _))
  exact Space.hom_ext fun _ x ↦ RootSeq.ext (funext fun n ↦ congrArg (·.app x) (h' n))

instance [IsPerfect p X] : IsIso (proj p X) :=
  ⟨homLift p (𝟙 X), hom_ext p (by simp), homLift_proj ..⟩

instance [PerfectRing A p] : IsIso (rootProj p A) := by
  let e := AlgEquiv.ofBijective (rootProj p A).hom (pfrobEquiv A p).bijective
  exact ⟨ConcreteCategory.ofHom e.symm.toAlgHom, by ext; exact e.symm_apply_apply _,
    by ext; exact e.apply_symm_apply _⟩

instance [PerfectRing A p] : IsPerfect p (Spec A) := by
  constructor
  intro B
  change Function.Bijective (fun f : A ⟶ rootAlg p B ↦ f ≫ rootProj p B)
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun f ↦ inv (rootProj p A) ≫ restrictMap (rootTwist p) f, ?_, ?_⟩
  · intro f
    beta_reduce
    rw [restrictMap_comp, restrict_rootProj, rootProj_naturality]
    simp
  · intro f
    beta_reduce
    rw [Category.assoc, rootProj_naturality]
    simp

lemma proj_bijective [PerfectRing A p] :
    Function.Bijective ((proj p X).app : _ → X A) := by
  constructor
  · intro x y e
    apply (pointEquiv _ _).injective
    apply hom_ext p
    simp only [pointEquiv_apply, ofPoint_comp, e]
  · intro x
    exact ⟨(homLift p (ofPoint x)).app (𝟙 _), by erw [← comp_app, homLift_proj, ofPoint_id]⟩

end perfection
end OAI.NumberTheory.Langlands.AG.Space
