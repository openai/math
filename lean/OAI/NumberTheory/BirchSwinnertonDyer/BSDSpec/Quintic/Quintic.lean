module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticPhase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticOver


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic

open Three89 Abelian IntermediateField
open scoped Classical

variable {H : IntermediateField ℚ ℂ} {d : FieldData H} {F A : Points ℚ}
  {M : Model F} {N : Kernel d F A}

/-- The subfield of H(√11) over which we can solve a given class. -/
def solution (H : IntermediateField ℚ ℂ) (c : Code) : IntermediateField ℚ ℂ :=
  (if 5 ∣ c.1 then ⊥ else H) ⊔
    (if ∀ j, 2 ∣ (c.2 j - c.2 0) then ⊥ else ℚ⟮(Real.sqrt 11 : ℂ)⟯)

structure Optimal (X : Coding M N) : Prop where
  split (c) : Split A (X.z c) (solution H c)
  degree (c) : 0 < Module.finrank ℚ (solution H c)
  period (c) (n : ℕ) :
    Boundary A (n • X.z c) ↔ Module.finrank ℚ (solution H c) ∣ n
  index (c) (L : Type) [Field L] [CharZero L] :
    Split A (X.z c) L → Module.finrank ℚ (solution H c) ∣ Module.finrank ℚ L

/-! ## Coding the classes over H -/

def BoundaryOver (F : Points ℚ) (z : Galois H → (F.over H).geom) : Prop :=
  ∃ x, ∀ g, z g = (F.over H).act g x - x

def level (x : Five → ℤ) : Prop := ∀ j, 2 ∣ (x j - x 0)
def shift (a : Five) (x : Five → ℤ) : Five → ℤ := fun j => x (j-a)

structure Columns [NumberField H] (X : Coding M N) where
  z : Code →+ (Galois H → (F.over H).geom)
  /-- The cocycles are obtained by restriction to H and projection
  to the identity coordinate. -/
  ι : Ω →ₐ[ℚ] AlgebraicClosure H
  commutes (x : H) : ι (X.i x) = algebraMap _ _ x
  formula (g : Galois H) (g' : Galois ℚ) (h : ∀ x, g (ι x) = ι (g' x)) (c : Code) :
    z c g = forward F ι (N.chart X.i (X.z c g') 0)
  locally (C c) : LocallySplit (F.over H) C (z c)
  boundary (c) : BoundaryOver F (z c) ↔ level c.2
  exhaustive (C w) : LocallySplit (F.over H) C w → ∃ c, BoundaryOver F (w - z c)
  /-- Conjugation corresponds on the classes to cyclic shift.
  More precisely, on the cocycles themselves, with a possible
  sign (immaterial on classes). -/
  conjugation (a : Five) (σ : Gal(AlgebraicClosure H/ℚ))
    (lift : ∀ x : H, σ (algebraMap _ _ x) = algebraMap _ _ (d.rot a x))
    (g g' : Galois H) (h : ∀ x, σ (g x) = g' (σ x)) (c : Code) :
    forward F σ.toAlgHom (z c g) =
      let y := z (c.1, shift a c.2) g'
      if σ (ι X.u) = ι X.u then y else -y
  /-- The shift module of coefficients modulo `level` is simple. -/
  simple (B : AddSubgroup (Five → ℤ)) (proper : B ≠ ⊤) :
    (∀ x, level x → x ∈ B) → (∀ a, ∀ x ∈ B, shift a x ∈ B) →
    ∀ x ∈ B, level x

/-! ## The results -/

def Prior : Prop :=
  ∃ (H : IntermediateField ℚ ℂ) (_ : NumberField H) (_ : IsGalois ℚ H)
    (d : FieldData H) (F A : Points ℚ) (M : Model F) (N : Kernel d F A),
    F.IsAV ∧ A.IsAV ∧ ∃ X : Coding M N, Optimal X

def Result : Prop :=
  ∃ (H : IntermediateField ℚ ℂ) (_ : NumberField H) (_ : IsGalois ℚ H)
    (d : FieldData H) (F A : Points ℚ) (M : Model F) (N : Kernel d F A)
    (X : Coding M N),
    F.IsAV ∧ A.IsAV ∧ X.Exhaustive ∧ Optimal X ∧ Nonempty (Columns X) ∧
    ∃ v, Elliptic.IsPeriod F1 v ∧ Over H F v h ∧ Phase d A v h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic
