module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ArtinTwists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7.P7
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticFiber


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.OneClass

open Abelian CategoryTheory Filter

section
variable {K : Type} [Field K] [NumberField K]

/-- Labelled counts agree on the class of c (cofinitely, at good primes).
Test **geometric** Frobenius. We only ask for agreement for some choices
of the quotient map and Frobenius lifts; at unramified primes the class
doesn't depend on them. -/
def Matches {F : Type} [Field F] [Algebra K F] (A B : Points K) (c : Gal(F/K)) : Prop :=
  ∃ (π : Galois K →* Gal(F/K)) (φ : FinitePrime K → Galois K),
    P8.Restriction π ∧
    (∀ v, ∃ w : Prolong v, w.Arithmetic (φ v)) ∧
    ∀ᶠ v in cofinite, A.Good v → B.Good v → IsConj (π ((φ v)⁻¹)) c →
      A.count v 1 = B.count v 1

/-- Supported on generator powers of the class of c. -/
def Supported {G : Type} [Group G] (c : G) (χ : G → ℂ) : Prop :=
  ∀ g, χ g ≠ 0 → ∃ a : ℕ, a.Coprime (orderOf c) ∧ IsConj g (c ^ a)

structure Twist (A : Points K) (F : Type) [Field F] [Algebra K F] where
  V : Type
  [add : AddCommGroup V]
  [moduleC : Module ℂ V]
  [fin : FiniteDimensional ℂ V]
  τ : Representation ℂ Gal(F/K) V
  D : EulerProduct K
  valid : P8.IsArtin A 1 τ D
  order : ℕ
  coeff : ℂ
  leading : D.HasLeading order coeff

attribute [instance] Twist.add Twist.moduleC Twist.fin

variable {F : Type} [Field F] [Algebra K F] {A B : Points K}

/-- L-data for X−Y equal those for X'−Y'. -/
structure SameRatio (X Y : Twist A F) (X' Y' : Twist B F) : Prop where
  factors (v) : X.D v * Y'.D v = X'.D v * Y.D v
  L (s : ℂ) : 3/2 < s.re → X.D.L s / Y.D.L s = X'.D.L s / Y'.D.L s
  order : (X.order : ℤ) - Y.order = (X'.order : ℤ) - Y'.order
  coeff : X.coeff / Y.coeff = X'.coeff / Y'.coeff

end

def Determines : Prop :=
  ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    [IsGalois K F] (A B : Points K) (c : Gal(F/K)),
    A.IsAV → B.IsAV → Matches A B c →
    ∀ (X Y : Twist A F) (X' Y' : Twist B F) (χ : Gal(F/K) → ℂ),
      X.τ.character - Y.τ.character = χ → X'.τ.character - Y'.τ.character = χ →
      Supported c χ → SameRatio X Y X' Y'

def Recognizes : Prop :=
  ∀ (H : IntermediateField ℚ ℂ) [NumberField H] [IsGalois ℚ H] (d : Quintic.FieldData H)
    (F A : Points ℚ),
    F.IsAV → A.IsAV → Quintic.Model F → Quintic.Kernel d F A →
    ∀ (c : Gal(H/ℚ)) (B : Points ℚ), c ≠ 1 → B.IsAV → Matches A B c → Nonempty (A ≅ B)

structure Result : Prop where
  determines : Determines
  /-- In particular we can compare any two (one-dimensional) characters
  for a prime-degree cyclic extension, nonidentity class. Thus even the
  ratio of their leading coefficients is determined. -/
  prime {G : Type} [Group G] (c : G) (χ : G → ℂ) :
    (Nat.card G).Prime → c ≠ 1 → χ 1 = 0 → Supported c χ
  /-- Compatibility with the absolute-group convention (as in
  the opening derivative formulas). -/
  inflation {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    [IsGalois K F] (A : Points K) {T : Type} [AddCommGroup T] [Module ℂ T]
    [FiniteDimensional ℂ T] (τ : Representation ℂ Gal(F/K) T)
    (π : Galois K →* Gal(F/K)) (D : EulerProduct K) :
    A.IsAV → P8.Restriction π →
    (P8.IsArtin A 1 τ D ↔ P7.IsTwist A (MonoidHom.comp τ π) D)
  recognizes : Recognizes

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.OneClass
