module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Semiring

/-!
# Modular spectral points

Compare singleton tensors using the asymptotic preorder.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S : Type} [Field K]

/-- Preorder. For finite nonempty S. -/
def BelowMod (x y : Obj K S) : Prop := AsymptoticOrder {x} {y}

def Point.Modular (φ : Point K S) : Prop :=
  ∀ x y : Obj K S, BelowMod x y → φ x ≤ φ y

/-- Scaled functional on finite sites, in the modular sense. -/
def ModScale (p : Obj K S → ℝ) : Prop :=
  (∀ x, p x = 0) ∨
  ∃ φ : Point K S, φ.Modular ∧ ∃ a : ℝ, 0 < a ∧ ∀ x, p x = a * Real.logb 2 (φ x)

/-- Rates are modular if every finite subsystem is. -/
def IsModRates (p : Obj K S → ℝ) : Prop :=
  ∀ s : Finset S, ModScale (fun x => p (Obj.map (Subtype.val : s → S) x))

/-- Common spectral comparison. Also records compatibility
of the preorder, rational-to-K comparison and extension,
and system identification. -/
class ModularLaws : Prop where
  order (K S : Type) [Field K] [Finite S] [Nonempty S]
    [CommSemiring (TensorClass K S)] (_ : TensorClassOps K S) :
    ∃ r : TensorClass K S → TensorClass K S → Prop,
      (∀ x y : Obj K S, r (tensorClass x) (tensorClass y) ↔ BelowMod x y) ∧
      (∀ x, r x x) ∧
      (∀ x y z, r x y → r y z → r x z) ∧
      (∀ x y z, r x y → r (x+z) (y+z)) ∧
      (∀ x y z, r x y → r (x*z) (y*z)) ∧
      (Nontrivial S → ∀ m n : ℕ, r m n ↔ m ≤ n)
  res {K S : Type} [Field K] [Finite S] [Nonempty S]
    {x y : Obj K S} : y.Res x → BelowMod x y
  map {K S T : Type} [Field K] [Finite S] [Nonempty S] [Finite T]
    (f : S → T) (x y : Obj K S) :
    (BelowMod x y → BelowMod (Obj.map f x) (Obj.map f y)) ∧
    (Function.Injective f → BelowMod (Obj.map f x) (Obj.map f y) → BelowMod x y)

  comparison {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (x y : Obj K S) :
    BelowMod x y ↔ ∀ φ : Point K S, φ.Modular → φ x ≤ φ y

  reflect {K F S : Type} [Field K] [Field F] [Finite S] [Nonempty S]
    (σ : K →+* F) (x y : Obj K S) :
    BelowMod (Obj.base σ x) (Obj.base σ y) → BelowMod x y

  extend {K F S : Type} [Field K] [Field F] [Finite S] [Nontrivial S]
    (σ : K →+* F) (φ : Point K S) (_ : φ.Modular) :
    ∃ ψ : Point F S, ψ.Modular ∧ ∀ x, ψ (Obj.base σ x) = φ x

  closed (K S : Type) [Field K] [Finite S] [Nontrivial S] :
    IsClosed {φ : Point K S | φ.Modular}

  normalized {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (φ : Point K S) :
    φ.Modular ↔ ∃ p : Price K S, p.width id = 1 ∧ ∀ x, p.ρ x = φ x

  system {K S : Type} [Field K] (p : Obj K S → ℝ) :
    IsPrice p ↔ IsModRates p
  finite {K S : Type} [Field K] [Finite S] (p : Obj K S → ℝ) :
    IsPrice p ↔ ModScale p

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
