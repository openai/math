module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Pow
public import Mathlib.Analysis.Complex.Circle


noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Correspond

open Matrix
open scoped Kronecker

abbrev q : Subfield ℂ := (Rat.castHom ℂ).fieldRange
abbrev Mat (I : Type) := Matrix I I ℂ
abbrev Tuple (n : ℕ) (I : Type) := Fin n → I

/-- Indices in homology for n copies, and for self-product. -/
abbrev Times (n : ℕ) (I : Type) := Fin n × I
abbrev Twice (I : Type) := I ⊕ I

variable {I C : Type}

def copies (n : ℕ) (a : Mat I) : Mat (Times n I) :=
  (1 : Mat (Fin n)) ⊗ₖ a

def both (a : Mat I) : Mat (Twice I) := fromBlocks a 0 0 a
def first [DecidableEq I] (a : Mat I) : Mat (Twice I) := fromBlocks a 0 0 1

/-- Hodge rotations. -/
abbrev Motion (I : Type) := Circle → Mat I

def Motion.times (N : Motion I) (n : ℕ) : Motion (Times n I) :=
  fun s => copies n (N s)

def Motion.twice (N : Motion I) : Motion (Twice I) :=
  fun s => both (N s)

variable [Fintype I] [DecidableEq I]

/-- Input for divisor classes. -/
structure Divisor (N : Motion I) (P : Mat I) : Prop where
  rat (i j) : P i j ∈ q
  skew : Pᵀ = -P
  hodge (s) : (N s)ᵀ * P * N s = P

/-- Input on synthetic pairings, connecting separate column β
and row r across Frobenius transport D. -/
def Pairing (N : Motion I) (D : C → Mat I) : Prop :=
  ∀ (d : ℕ) (β r : Tuple (2*d) I → ℂ),
    (∀ i, β i ∈ q) → (∀ i, r i ∈ q) →
    (∀ s, (mpow (2*d) (N s)) *ᵥ β = β) →
    (∀ s, r ᵥ* (mpow (2*d) (N s)) = r) →
    ∃ a : ℚ, ∀ c, r ⬝ᵥ ((mpow (2*d) (D c)) *ᵥ β) = a

/-- Target statement from graph argument. -/
def Goal : Prop :=
  ∀ {I C : Type} [Fintype I] [DecidableEq I]
    (N : Motion I) (P : Mat I), Divisor N P → P.det ≠ 0 →
  ∀ (n : ℕ) (F : C → Mat I),
    Pairing (N.times n).twice (fun c => first (copies n (F c))) →
  ∀ (t : Mat (Tuple n I)), (∀ i j, t i j ∈ q) →
    (∀ s, t * mpow n (N s) = mpow n (N s) * t) →
      ∃ a : ℚ, ∀ c, (t * mpow n (F c)).trace = a

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Correspond
