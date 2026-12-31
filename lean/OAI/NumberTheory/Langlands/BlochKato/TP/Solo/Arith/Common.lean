module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Mink
public import Mathlib.NumberTheory.NumberField.Basic
public import OAI.ArithmeticGeometry.Langlands.PClosure
public import Mathlib.Topology.Instances.Matrix

/-!
# Arithmetic packet interfaces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

namespace Arith

open Matrix NumberField Module

variable (E : Type) [Field E] [NumberField E]

/-- The first of two integral-basis columns (`Ports.IDX`). -/
abbrev Line := Module.Free.ChooseBasisIndex ℤ (𝓞 E)

abbrev Twin := Fin 2 × Line E

variable {E}

/-- Integral multiplication. -/
def L (z : 𝓞 E) : Matrix (Line E) (Line E) ℤ :=
  Algebra.leftMulMatrix (RingOfIntegers.basis E) z

/-- Projection to the first column. -/
def pr (R : Type) [Semiring R] (E : Type) [Field E] [NumberField E]
    [DecidableEq (Line E)] : Matrix (Line E) (Twin E) R :=
  (1 : Matrix (Twin E) (Twin E) R).submatrix (Prod.mk 0) id

variable [DecidableEq (Line E)] {J : Type} [Fintype J] [DecidableEq J]
  {p : ℕ} [Fact p.Prime]

structure XP (x : Matrix (Twin E) J ℝ) : Prop where
  left : ∃ B, B * (pr ℝ E * x) = (1 : Matrix J J ℝ)
  intertwine (z : 𝓞 E) :
    ∃ U : Matrix J J ℝ, (L z).map (Int.cast : ℤ → ℝ) * (pr ℝ E * x) = pr ℝ E * x * U

structure PP (π : Matrix J (Line E) ℤ_[p]) : Prop where
  right : ∃ B, π * B = (1 : Matrix J J ℤ_[p])
  intertwine (z : 𝓞 E) :
    ∃ U : Matrix J J ℤ_[p], π * (L z).map (Int.cast : ℤ → ℤ_[p]) = U * π

def MKGoal : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [DecidableEq (Line E)]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {p : ℕ} [Fact p.Prime]
    (x : Matrix (Twin E) J ℝ) (π : Matrix J (Line E) ℤ_[p]),
    XP x → PP π → Mink x (π * pr ℤ_[p] E)

open scoped ComplexConjugate

/-- Arch incidence interface (pointed to the chosen places). -/
def XPGoal : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [DecidableEq (Line E)]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {S T : Type} [Fintype S] [Fintype T] (τ : S ≃ (E →ₐ[ℚ] ℂ)) (c : T → S)
    (a : Basis (Twin E) ℝ (S → ℂ)) (b : Basis J ℝ (T → ℂ)),
    Function.Injective c → (∀ i j, ∃ z, τ (c i) z ≠ conj (τ (c j) z)) →
    (∀ r i s, a (r,i) s = τ s (integralBasis E i) * Complex.basisOneI r) →
    (∀ z : 𝓞 E,
      pr ℝ E * Algebra.leftMulMatrix a (fun s => τ s z) =
      (L z).map (Int.cast : ℤ → ℝ) * pr ℝ E) →
    ∃ x : Matrix (Twin E) J ℝ, XP x ∧
      ∀ y, Algebra.leftMulMatrix a y * x = x * Algebra.leftMulMatrix b (y ∘ c)

def loci (σ : E →ₐ[ℚ] QpBar p) :=
  Set.range (fun z : 𝓞 E => (σ z, (L z).map (Int.cast : ℤ → ℤ_[p]) * pr ℤ_[p] E))

def Focus (σ : E →ₐ[ℚ] QpBar p) (K : IntermediateField ℚ_[p] (QpBar p))
    (π : Matrix J (Line E) ℤ_[p]) (b : Basis J ℚ_[p] K) : Prop :=
  ∀ y N, (y,N) ∈ closure (loci σ) →
    ∃ v : K, ∃ U : Matrix J J ℤ_[p],
      v.val = y ∧
      U.map (algebraMap ℤ_[p] ℚ_[p]) = Algebra.leftMulMatrix b v ∧
      π * N = U * π * pr ℤ_[p] E

/-- Local incidence interface. -/
def PPGoal : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [DecidableEq (Line E)]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {p : ℕ} [Fact p.Prime]
    (σ : E →ₐ[ℚ] QpBar p) (K : IntermediateField ℚ_[p] (QpBar p))
    [FiniteDimensional ℚ_[p] K],
    K.toSubmodule = Submodule.span ℚ_[p] (Set.range (fun z : 𝓞 E => σ z)) →
    finrank ℚ_[p] K = Fintype.card J →
    ∃ (π : Matrix J (Line E) ℤ_[p]) (b : Basis J ℚ_[p] K), PP π ∧ Focus σ K π b

end Arith

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
