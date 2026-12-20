module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Space

/-!
# Turning a test point into a global point after base change

`Space.around` constructs a global point after extending base to the test ring.
`LR.induction_self` and `Space.induction_point` are convenient induction principles
to reduce questions on test points to questions on global points; they avoid
definitional mismatch of scalar actions in the test LR.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]

namespace LR

/-- A local base as test ring. -/
abbrev self (A : Type) [CommRing A] [IsLocalRing A] : LR A := of A A

/-- Canonical map to a test ring over this one. -/
def up (R : LR A) (S : LR R) :
    R →ₐ[A] S.restrict (algebraMap A R) :=
  ⟨algebraMap R S, fun _ => rfl⟩

@[simp]
theorem up_apply (R : LR A) (S : LR R) (a : R) :
    R.up S a = algebraMap R S a := rfl

theorem self_restrict_eq (R : LR A) :
    (self R).restrict (algebraMap A R) = R :=
  congrArg (@LR.mk A _ R _ _) (Algebra.algebra_ext _ _ (fun _ => rfl))

@[elab_as_elim]
theorem induction_self {motive : LR A → Prop}
    (step : ∀ (B : Type) [CommRing B] [IsLocalRing B] (φ : A →+* B),
      motive ((self B).restrict φ))
    (R : LR A) : motive R := by
  rw [← R.self_restrict_eq]
  apply step

end LR

namespace Space

variable {X Y : Space A} {R : LR A}

/-- Test point spread out after base change. -/
def around (x : X R) : pt R ⟶ X.base (algebraMap A R) where
  app {S} _ := X.mapOne (R.up S) x
  natural := by
    intro ι S T g _
    change X.mapOne (R.up T) x = X.map (g.restrict _) (fun i => X.mapOne (R.up (S i)) x)
    have h : Grid.thenMap (fun i => Grid.one (R.up (S i))) (g.restrict (algebraMap A R)) =
        Grid.one (R.up T) := by
      apply AlgHom.ext
      intro a
      exact g.commutes (a ())
    rw [mapOne, ← h, map_thenMap]
    rfl

theorem around_apply (x : X R) {S : LR R} (o : pt R S) :
    around x o = X.mapOne (R.up S) x := rfl

section Local

variable [IsLocalRing A]

/-- Global point evaluated at self. -/
def value (p : pt A ⟶ X) : X (LR.self A) := p (R := LR.self A) ()

def ofValue (x : X (LR.self A)) : pt A ⟶ X :=
  around x

theorem ofValue_apply (x : X (LR.self A)) (o : pt A R) :
    ofValue x o = X.mapOne (R := LR.self A) (S := R) (Algebra.ofId A R) x := rfl

@[simp] theorem value_ofValue (x : X (LR.self A)) : value (ofValue x) = x :=
  mapOne_id x

@[simp] theorem ofValue_value (p : pt A ⟶ X) : ofValue (value p) = p := by
  ext R o
  exact (p.natural_one (R := LR.self A) (S := R) (Algebra.ofId A R) ()).symm

theorem value_injective : Function.Injective (value (X := X)) :=
  Function.LeftInverse.injective ofValue_value

end Local

@[elab_as_elim]
theorem induction_point {motive : ∀ R : LR A, X R → Prop}
    (step : ∀ (B : Type) [CommRing B] [IsLocalRing B] (φ : A →+* B)
      (x : pt B ⟶ X.base φ),
      motive ((LR.self B).restrict φ) (value x))
    (R : LR A) (x : X R) : motive R x := by
  induction R using LR.induction_self with
  | step B φ =>
    have h := step B φ (ofValue (X := X.base φ) x)
    erw [value_ofValue] at h
    exact h

theorem around_map (f : X ⟶ Y) (x : X R) :
    around (f x) = around x ≫ f.base (algebraMap A R) :=
  Hom.ext _ _ fun _ => (f.natural_one _ x).symm

theorem around_restrict [IsLocalRing B] (φ : A →+* B)
    (x : X ((LR.self B).restrict φ)) :
    around x = ofValue (X := X.base φ) x := rfl

end Space

end OAI.NumberTheory.BSD.RADCOM.AG
