module

public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
public import OAI.NumberTheory.Langlands.AG.SpaceBaseChange

/-!
# Perfection of spaces

Over a perfect base, the perfection functor is an inverse limit over
Frobenius with suitable twists (base change along successive powers
of inverse Frobenius on the base).
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {A B C : CommAlgCat.{0} k}
variable {X Y Z : Space k}

/-- Inverse Frobenius on the base. -/
def rootTwist : k →+* k := (pfrobEquiv k p).symm.toRingHom

/-- Inverse Frobenius twist of an algebra. -/
abbrev rootAlg (A : CommAlgCat.{0} k) := restrictAlg (rootTwist p) A

/-- Frobenius as a morphism from the inverse twist. -/
def rootProj (A : CommAlgCat.{0} k) : rootAlg p A ⟶ A :=
  ConcreteCategory.ofHom (C := CommAlgCat k) {
    toRingHom := pfrob A p
    commutes' r := by
      show (algebraMap k A ((pfrobEquiv k p).symm r))^p = _
      rw [← map_pow]
      exact congrArg _ ((pfrobEquiv k p).apply_symm_apply r)
  }

lemma restrict_rootProj :
    restrictMap (rootTwist p) (rootProj p A) = rootProj p (rootAlg p A) := rfl

lemma rootProj_naturality (φ : A ⟶ B) :
    restrictMap (rootTwist p) φ ≫ rootProj p B = rootProj p A ≫ φ := by
  ext a
  exact (map_pow φ.hom (show A from a) p).symm

namespace Space

/-- A space whose relative Frobenius is invertible. -/
class IsPerfect (X : Space k) : Prop where
  bijective (A : CommAlgCat.{0} k) : Function.Bijective (X.map (rootProj p A))

/-- Relative Frobenius from the inverse twist. -/
def rootProjHom (X : Space k) : X.baseChange (rootTwist p) ⟶ X where
  app := X.map (rootProj p _)
  naturality φ x := by
    change X.map _ (X.map _ x) = X.map _ (X.map _ x)
    erw [← map_comp, ← map_comp, rootProj_naturality]

/-- The nth base-changed space. -/
def rootStage (X : Space k) : ℕ → Space k
  | 0 => X
  | n+1 => (rootStage X n).baseChange (rootTwist p)

/-- Morphism on the nth stage. -/
def Hom.rootStage (f : X ⟶ Y) : ∀ n : ℕ, X.rootStage p n ⟶ Y.rootStage p n
  | 0 => f
  | n+1 => (Hom.rootStage f n).baseChange (rootTwist p)

lemma Hom.rootStage_id (n : ℕ) : Hom.rootStage p (𝟙 X) n = 𝟙 _ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Hom.rootStage, ih]; rfl

lemma Hom.rootStage_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (f ≫ g).rootStage p n = f.rootStage p n ≫ g.rootStage p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Hom.rootStage, ih]; rfl

/-- Transition in the Frobenius tower. -/
def rootStep (X : Space k) (n : ℕ) :
    X.rootStage p (n+1) ⟶ X.rootStage p n :=
  rootProjHom p (X.rootStage p n)

/-- Compatible point of the Frobenius tower. -/
@[ext] structure RootSeq (X : Space k) (A : CommAlgCat.{0} k) where
  val (n : ℕ) : (X.rootStage p n) A
  step (n : ℕ) : (X.rootStep p n).app (val (n+1)) = val n

/-- Perfection of a space. -/
def perfection (X : Space k) : Space k where
  obj := RootSeq p X
  map φ x :=
    ⟨fun n ↦ (X.rootStage p n).map φ (x.val n),
      fun n ↦ by rw [Hom.naturality, x.step]⟩
  map_id x := RootSeq.ext (funext fun _ ↦ map_id ..)
  map_comp φ ψ x := RootSeq.ext (funext fun n ↦ map_comp _ φ ψ (x.val n))

/-- Projection to a finite stage. -/
@[simps] def perfection.π (X : Space k) (n : ℕ) : X.perfection p ⟶ X.rootStage p n where
  app x := x.val n
  naturality _ _ := rfl

/-- Projection to the original space. -/
def perfection.proj (X : Space k) : X.perfection p ⟶ X := π p X 0

/-- Functoriality. -/
def Hom.perfection (f : X ⟶ Y) : X.perfection p ⟶ Y.perfection p where
  app x :=
    ⟨fun n ↦ (f.rootStage p n).app (x.val n),
      fun n ↦ ((f.rootStage p n).naturality (rootProj p _) _).symm.trans
        (congrArg (f.rootStage p n).app (x.step n))⟩
  naturality φ x := RootSeq.ext (funext fun n ↦ (f.rootStage p n).naturality φ (x.val n))

@[simp] lemma Hom.perfection_id : Hom.perfection p (𝟙 X) = 𝟙 _ :=
  Space.hom_ext fun _ x ↦ RootSeq.ext (funext fun n ↦ congrArg (·.app (x.val n)) (Hom.rootStage_id p n))

@[simp] lemma Hom.perfection_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).perfection p = f.perfection p ≫ g.perfection p :=
  Space.hom_ext fun _ x ↦ RootSeq.ext (funext fun n ↦
    congrArg (·.app (x.val n)) (Hom.rootStage_comp p f g n))

/-- Perfection as a functor. -/
def perfectionFunctor : Space k ⥤ Space k where
  obj := perfection p
  map := Hom.perfection p
  map_id _ := Hom.perfection_id p
  map_comp _ _ := Hom.perfection_comp p _ _

@[reassoc]
lemma Hom.perfection_proj (f : X ⟶ Y) :
    f.perfection p ≫ Space.perfection.proj p Y = Space.perfection.proj p X ≫ f := rfl

namespace perfection

lemma map_val (φ : A ⟶ B) (x : (X.perfection p) A) (n : ℕ) :
    ((X.perfection p).map φ x).val n = (X.rootStage p n).map φ (x.val n) := rfl

lemma hom_val (f : X ⟶ Y) (x : (X.perfection p) A) (n : ℕ) :
    ((f.perfection p).app x).val n = (f.rootStage p n).app (x.val n) := rfl

/-- A cone induces a map into the perfection. -/
def lift (f : ∀ n, Y ⟶ X.rootStage p n)
    (h : ∀ n, f (n+1) ≫ X.rootStep p n = f n) : Y ⟶ X.perfection p where
  app y :=
    ⟨fun n ↦ (f n).app y, fun n ↦ congrArg (·.app y) (h n)⟩
  naturality φ y := RootSeq.ext (funext fun n ↦ (f n).naturality φ y)

lemma lift_π (f : ∀ n, Y ⟶ X.rootStage p n)
    (h : ∀ n, f (n+1) ≫ X.rootStep p n = f n) (n : ℕ) :
    lift p f h ≫ π p X n = f n := rfl

/-- Dropping the first term in the sequence. -/
def drop (x : (X.perfection p) A) : (X.perfection p) (rootAlg p A) :=
  ⟨fun n ↦ x.val (n+1), fun n ↦ x.step (n+1)⟩

instance : IsPerfect p (X.perfection p) := by
  constructor
  intro A
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨drop p, ?_, ?_⟩
  · exact fun x ↦ RootSeq.ext (funext fun n ↦ x.step n)
  · exact fun x ↦ RootSeq.ext (funext fun n ↦ x.step n)


end perfection
end Space
end OAI.NumberTheory.Langlands.AG
