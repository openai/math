module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Fn

/-! # Affine spaces and their universal property -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

namespace Space

/-- A morphism bijective on points yields an isomorphism. -/
def Hom.isoOfBijective (f : X ⟶ Y) (h : ∀ R, Function.Bijective (f (R := R))) : X ≅ Y where
  hom := f
  inv := {
    app {R} := (Equiv.ofBijective _ (h R)).symm
    natural {ι R S} g x := by
      apply (h S).1
      rw [f.natural]
      have e (T) (y : Y T) : f ((Equiv.ofBijective _ (h T)).symm y) = y :=
        Equiv.apply_symm_apply (Equiv.ofBijective _ (h T)) y
      simp_rw [e]
  }
  hom_inv_id := Hom.ext _ _ fun {_} x =>
    Equiv.symm_apply_apply (Equiv.ofBijective _ (h _)) x
  inv_hom_id := Hom.ext _ _ fun {_} x =>
    Equiv.apply_symm_apply (Equiv.ofBijective _ (h _)) x

@[simp] lemma Hom.isoOfBijective_hom (f : X ⟶ Y)
    (h : ∀ R, Function.Bijective (f (R := R))) : (f.isoOfBijective h).hom = f := rfl

lemma bijective_hom (e : X ≅ Y) (R) : Function.Bijective (e.hom (R := R)) :=
  ⟨Function.LeftInverse.injective (g := e.inv (R := R)) (inv_hom_apply e),
    fun y => ⟨_, hom_inv_apply e y⟩⟩

def prodIso {W : Space A} (e : X ≅ Y) (d : Z ≅ W) : X.prod Z ≅ Y.prod W where
  hom := e.hom.prod d.hom
  inv := e.inv.prod d.inv
  hom_inv_id := Hom.ext _ _ fun x => Prod.ext (inv_hom_apply e x.1) (inv_hom_apply d x.2)
  inv_hom_id := Hom.ext _ _ fun x => Prod.ext (hom_inv_apply e x.1) (hom_inv_apply d x.2)

def evalReg {R} (x : X R) : X.Reg →ₐ[A] R := (Fn.eval x).comp X.Reg.val

@[simp] lemma evalReg_apply {R} (x : X R) (s : X.Reg) : evalReg x s = s.val x := rfl

end Space

open Space

/-- Affine spectrum of an algebra. -/
abbrev Spec (A B : Type) [CommRing A] [CommRing B] [Algebra A B] : Space A where
  pts R := B →ₐ[A] R
  map g x := g.comp (AlgHom.pi x)
  map_proj _ _ _ := rfl
  map_thenMap _ _ _ := rfl

namespace Spec

variable [Algebra A B] [Algebra A C]

/-- Raw coordinates on an affine. -/
def coord (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B →ₐ[A] (Spec A B).Fn where
  toFun b _ x := x b
  map_one' := Fn.ext _ _ fun x => map_one x
  map_zero' := Fn.ext _ _ fun x => map_zero x
  map_mul' b c := Fn.ext _ _ fun x => map_mul x b c
  map_add' b c := Fn.ext _ _ fun x => map_add x b c
  commutes' a := Fn.ext _ _ fun x => x.commutes a

@[simp] lemma coord_apply {R} (b : B) (x : Spec A B R) : coord A B b x = x b := rfl

lemma coord_mem (A : Type) [CommRing A] [Algebra A B] (b : B) :
    coord A B b ∈ (Spec A B).Reg :=
  fun _ _ => rfl

def reg (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B →ₐ[A] (Spec A B).Reg :=
  (coord A B).codRestrict _ (coord_mem A)

@[simp] lemma reg_val (A : Type) [CommRing A] [Algebra A B] (b : B) :
    (reg A B b).val = coord A B b := rfl

def lift (φ : B →ₐ[A] X.Reg) : X ⟶ Spec A B where
  app x := (evalReg x).comp φ
  natural g x := AlgHom.ext fun b => (φ b).prop ⟨g,x⟩

@[simp] lemma lift_apply (φ : B →ₐ[A] X.Reg) {R} (x : X R) (b : B) :
    lift φ x b = (φ b).val x := rfl

def homEquiv : (X ⟶ Spec A B) ≃ (B →ₐ[A] X.Reg) where
  toFun f := f.reg.comp (reg A B)
  invFun := lift
  left_inv _ := rfl
  right_inv _ := rfl

def map (φ : B →ₐ[A] C) : Spec A C ⟶ Spec A B where
  app x := x.comp φ
  natural _ _ := rfl

@[simp] lemma map_apply (φ : B →ₐ[A] C) {R} (x : Spec A C R) :
    map φ x = x.comp φ := rfl

def iso (e : B ≃ₐ[A] C) : Spec A C ≅ Spec A B where
  hom := map e.toAlgHom
  inv := map e.symm.toAlgHom
  hom_inv_id := Hom.ext _ _ fun x => AlgHom.ext fun b =>
    congrArg (fun c => x c) (e.apply_symm_apply b)
  inv_hom_id := Hom.ext _ _ fun x => AlgHom.ext fun b =>
    congrArg (fun c => x c) (e.symm_apply_apply b)

/-- Tautological point. -/
def taut (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    pt B ⟶ (Spec A B).base (algebraMap A B) where
  app {R} _ := ⟨algebraMap B R, fun _ => rfl⟩
  natural g _ := AlgHom.ext fun b => (g.commutes b).symm

/-- Graph of the tautological point. -/
def pair (B : Type) [CommRing B] [Algebra A B] (X : Space A) :
    X.base (algebraMap A B) ⟶ ((Spec A B).prod X).base (algebraMap A B) :=
  Hom.pair (toPt _ ≫ taut A B) (𝟙 _)

/-- Affine chart associated to a tuple. -/
def chart {ι : Type} {R : ι → LR A} (x : ∀ i, X (R i)) :
    Spec A (∀ i, R i) ⟶ X where
  app g := X.map g x
  natural g y := X.map_thenMap y g x

@[simp] lemma chart_apply {ι : Type} {R : ι → LR A} (x : ∀ i, X (R i))
    {S} (g : Spec A (∀ i, R i) S) :
    chart x g = X.map g x := rfl

def atPt {R : LR A} (x : X R) : Spec A R ⟶ X where
  app f := X.mapOne f x
  natural g y := X.map_thenMap (fun i => Grid.one (y i)) g _

@[simp] lemma atPt_apply {R : LR A} (x : X R) {S} (f : Spec A R S) :
    atPt x f = X.mapOne f x := rfl

def ptIso (A : Type) [CommRing A] : pt A ≅ Spec A A where
  hom := taut A A
  inv := toPt _
  hom_inv_id := rfl
  inv_hom_id := Hom.ext _ _ fun x => AlgHom.ext fun a =>
    (x.commutes a).symm

end Spec

namespace Space

/-- Isomorphic to an affine spectrum. -/
def IsAffine (X : Space A) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B), Nonempty (X ≅ Spec A B)

lemma IsAffine.of_iso (h : X.IsAffine) (e : X ≅ Y) : Y.IsAffine := by
  obtain ⟨B, _, _, ⟨d⟩⟩ := h
  exact ⟨B, _, _, ⟨e.symm ≪≫ d⟩⟩

lemma IsAffine.spec (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    (Spec A B).IsAffine :=
  ⟨B, _, _, ⟨Iso.refl _⟩⟩

lemma IsAffine.pt (A : Type) [CommRing A] : (pt A).IsAffine :=
  ⟨A, _, _, ⟨Spec.ptIso A⟩⟩

variable {φ : A →+* B} {W : Space B}

def sigmaPts (f : W ⟶ X.base φ) : (Σ (R : LR B), W R) → Σ (R : LR A), X R :=
  fun ⟨R,x⟩ => ⟨R.restrict φ, f x⟩

def sigmaTest (f : W ⟶ X.base φ) :
    (Σ (R : LR B), W.Test R) → Σ (R : LR A), X.Test R :=
  fun ⟨R,t⟩ => ⟨R.restrict φ, (t.post f).restrict⟩

/-- A morphism presenting the same space over a different base. -/
structure IsRelIso (f : W ⟶ X.base φ) : Prop where
  pts : Function.Bijective (sigmaPts f)
  tests : Function.Surjective (sigmaTest f)

end Space

end OAI.NumberTheory.BSD.RADCOM.AG
