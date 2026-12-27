module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MatrixUniversal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kar.Kar

/-!
# Finite projective matrices

`MatP R` denotes the idempotent completion of `Mat R`. We extend evaluation;
it still commutes strictly with prolongation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace BSD.SharedCat

/-- Finite projectives as summands of based free modules. -/
abbrev MatP (R : Type*) [Ring R] := Karoubi (Mat R)

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

namespace MatP

/-- Free modules are projective. -/
abbrev free (R : Type*) [Ring R] : Mat R ⥤ MatP R := toKaroubi _

/-- Free module of rank 1. -/
abbrev unit (R : Type*) [Ring R] : MatP R := (free R).obj (Mat.unit R)

theorem generator (R : Type*) [Ring R] : AddGenerator (unit R) :=
  (Mat.generator R).map _ fun X => ⟨X.X,X.decompId_i,X.decompId_p,X.decompId.symm⟩

/-- Scalar multiplication on the generator. -/
def scalar (r : R) : unit R ⟶ unit R := (free R).map (Mat.scalar r)

theorem scalar_surjective : Function.Surjective (scalar (R := R)) := by
  intro f
  obtain ⟨r,hr⟩ := Mat.scalar_surjective f.f
  exact ⟨r, Karoubi.hom_ext _ _ hr⟩

variable (φ : R →+* S)

/-- Extension of scalars. -/
@[instance_reducible]
def prolong : MatP R ⥤ MatP S :=
  Kar.map (Mat.prolong φ)

instance : (prolong φ).Additive := by unfold prolong; infer_instance

@[simp] theorem prolong_X (X : MatP R) :
    ((prolong φ).obj X).X = (Mat.prolong φ).obj X.X := rfl

@[simp] theorem prolong_p (X : MatP R) :
    ((prolong φ).obj X).p = (Mat.prolong φ).map X.p := rfl

@[simp] theorem prolong_f {X Y : MatP R} (f : X ⟶ Y) :
    ((prolong φ).map f).f = (Mat.prolong φ).map f.f := rfl

theorem prolong_comp (ψ : S →+* T) :
    prolong (ψ.comp φ) = prolong φ ⋙ prolong ψ := rfl

theorem prolong_id : prolong (.id R) = 𝟭 _ := rfl

/-- Prolongation on free modules. -/
def freeProlong : free R ⋙ prolong φ ≅ Mat.prolong φ ⋙ free S :=
  Kar.toMapIso (Mat.prolong φ)

@[simp] theorem freeProlong_hom (X : Mat R) :
    ((freeProlong φ).hom.app X).f = 𝟙 _ := rfl

@[simp] theorem freeProlong_inv (X : Mat R) :
    ((freeProlong φ).inv.app X).f = 𝟙 _ := rfl

end MatP

namespace RObj

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
variable [IsIdempotentComplete C]

variable (A : RObj R C)

/-- Evaluation extended to projectives. -/
@[instance_reducible]
def evalP : MatP R ⥤ C := Kar.extend A.eval

instance : A.evalP.Additive := by unfold evalP; infer_instance

/-- Inclusion of the evaluated summand. -/
def incl (P : MatP R) : A.evalP.obj P ⟶ A.eval.obj P.X :=
  Kar.inc A.eval P

/-- Projection onto the evaluated summand. -/
def proj (P : MatP R) : A.eval.obj P.X ⟶ A.evalP.obj P :=
  Kar.proj A.eval P

@[reassoc (attr := simp)] theorem incl_proj (P : MatP R) :
    A.incl P ≫ A.proj P = 𝟙 _ :=
  Kar.inc_proj ..

@[reassoc (attr := simp)] theorem proj_incl (P : MatP R) :
    A.proj P ≫ A.incl P = A.eval.map P.p :=
  Kar.proj_inc ..

instance (P : MatP R) : Mono (A.incl P) := mono_of_mono_fac (A.incl_proj P)

instance (P : MatP R) : Epi (A.proj P) := epi_of_epi_fac (A.incl_proj P)

@[reassoc] theorem evalP_incl {P Q : MatP R} (f : P ⟶ Q) :
    A.evalP.map f ≫ A.incl Q = A.incl P ≫ A.eval.map f.f :=
  Kar.map_inc ..

@[reassoc] theorem proj_evalP {P Q : MatP R} (f : P ⟶ Q) :
    A.proj P ≫ A.evalP.map f = A.eval.map f.f ≫ A.proj Q :=
  Kar.proj_map ..

/-- Evaluation on free modules. -/
def freeEval : MatP.free R ⋙ A.evalP ≅ A.eval :=
  Kar.extendIso A.eval

theorem freeEval_hom (M : Mat R) :
    A.freeEval.hom.app M = A.incl ((MatP.free R).obj M) := rfl

theorem freeEval_inv (M : Mat R) :
    A.freeEval.inv.app M = A.proj ((MatP.free R).obj M) := rfl

/-- Identification on the projective generator. -/
def evalPUnit : A.evalP.obj (MatP.unit R) ≅ A.X :=
  A.freeEval.app _ ≪≫ A.evalUnit

lemma evalP_scalar (r : R) :
    A.evalPUnit.inv ≫ A.evalP.map (MatP.scalar r) ≫ A.evalPUnit.hom = A.act r := by
  unfold evalPUnit
  change (_ ≪≫ _).inv ≫ (MatP.free R ⋙ A.evalP).map (Mat.scalar r) ≫ _ = _
  erw [Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv, NatTrans.naturality_assoc,
    Category.assoc, Iso.inv_hom_id_app_assoc]
  exact A.eval_scalar r

variable {A} {B D : RObj R C}

/-- Naturality. -/
def evalPMap (f : A ⟶ B) : A.evalP ⟶ B.evalP :=
  Kar.extendNat (evalMap f)

@[simp] theorem evalPMap_id : evalPMap (𝟙 A) = 𝟙 _ := by
  unfold evalPMap
  rw [evalMap_id, Kar.extendNat_id]
  rfl

@[simp] theorem evalPMap_comp (f : A ⟶ B) (g : B ⟶ D) :
    evalPMap (f ≫ g) = evalPMap f ≫ evalPMap g := by
  unfold evalPMap
  rw [evalMap_comp, Kar.extendNat_comp]

@[reassoc] theorem evalPMap_incl (f : A ⟶ B) (P : MatP R) :
    (evalPMap f).app P ≫ B.incl P = A.incl P ≫ (evalMap f).app P.X :=
  Kar.extendNat_inc ..

@[reassoc] theorem proj_evalPMap (f : A ⟶ B) (P : MatP R) :
    A.proj P ≫ (evalPMap f).app P = (evalMap f).app P.X ≫ B.proj P :=
  Kar.proj_extendNat ..

lemma evalPUnit_hom_natural (f : A ⟶ B) :
    (evalPMap f).app (MatP.unit R) ≫ B.evalPUnit.hom = A.evalPUnit.hom ≫ f.hom := by
  unfold evalPUnit
  erw [Iso.trans_hom, Iso.app_hom, freeEval_hom, evalPMap_incl_assoc,
    evalUnit_hom_naturality, Iso.trans_hom, Category.assoc]
  rfl

/-- Evaluation bifunctor on projectives. -/
@[instance_reducible, simps]
def evaluationP : RObj R C ⥤ MatP R ⥤ C where
  obj := evalP
  map := evalPMap

instance : (evaluationP (R := R) (C := C)).Full := by
  change (evaluation ⋙ functorExtension (Mat R) C).Full
  infer_instance

instance : (evaluationP (R := R) (C := C)).Faithful := by
  change (evaluation ⋙ functorExtension (Mat R) C).Faithful
  infer_instance

variable (φ : R →+* S) (A : RObj S C)

theorem evalP_res : (A.res φ).evalP = MatP.prolong φ ⋙ A.evalP := rfl

theorem incl_res (P : MatP R) :
    (A.res φ).incl P = A.incl ((MatP.prolong φ).obj P) := rfl

theorem proj_res (P : MatP R) :
    (A.res φ).proj P = A.proj ((MatP.prolong φ).obj P) := rfl

theorem evalPMap_restrict {A B : RObj S C} (f : A ⟶ B) :
    evalPMap ((restrict φ).map f) =
      Functor.whiskerLeft (MatP.prolong φ) (evalPMap f) := rfl

end RObj
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
