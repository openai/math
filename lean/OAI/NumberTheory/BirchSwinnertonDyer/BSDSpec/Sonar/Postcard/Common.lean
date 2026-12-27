module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.FieldTheory.Galois.GaloisClosure


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace

/-- Pick **any** `x` with `p x`, then continue with `q x`.
Asserts both availability and success for all choices. -/
def pick {α : Type*} (p q : α → Prop) : Prop :=
  (∃ x, p x) ∧ ∀ x, p x → q x

abbrev Ext (K : Type) [Field K] :=
  FiniteGaloisIntermediateField K (AlgebraicClosure K)

variable {K : Type} [Field K]

abbrev restr (L : Ext K) : Galois K →* Gal(L/K) := AlgEquiv.restrictNormalHom L

variable [NumberField K] (F : Frame K)

/-- Geometric Frobenius. -/
def geo (L : Ext K) (v : F.V) : Gal(L/K) :=
  restr L ((F.frob v)⁻¹)

/-- Unramified outside S. -/
def Clear (S : Finset F.V) (L : Ext K) : Prop :=
  ∀ v ∉ S, ∀ σ ∈ F.inertia v, restr L σ = 1

/-- Test each such field separately, for a fixed degree bound. -/
def Family (S : Finset F.V) (d : ℕ) (L : Ext K) : Prop :=
  Clear F S L ∧ Nat.card Gal(L/K) ≤ d

/-- For probing/learning, e.g., a representation of bounded image.
We can use the compositum of the family. -/
def Cover (S : Finset F.V) (d : ℕ) (L : Ext K) : Prop :=
  Clear F S L ∧ ∀ L', Family F S d L' → L' ≤ L

def matrixBound (g b : ℕ) : ℕ :=
  b ^ ((2*g)^2)

/-- All bad places captured by S. -/
def Safe (S : Finset F.V) (A : Points K) : Prop :=
  ∀ v ∉ S, A.Good (F.index v)

def Above (S : Finset F.V) (p : ℕ) : Prop :=
  ∀ v, (F.p v).val = p → v ∈ S

/-- At most a θ-fraction wrong data on a sample T. -/
def ErrOK (T : Finset F.V) (θ : ℚ) (y : T → ℕ) (A : Points K) : Prop :=
  ({v : T | y v ≠ A.count (F.index v) 1}.ncard : ℚ) ≤ θ * T.card

/-- Finite search space. -/
structure Box (n q : ℕ) (P : Polynomial ℤ) : Prop where
  monic : P.Monic
  degree : P.natDegree ≤ n
  coeff (i) : (P.coeff i).natAbs ≤ (1+q)^n

abbrev toC (P : Polynomial ℤ) : Polynomial ℂ :=
  P.map (Int.castRingHom ℂ)

/-- Monic characteristic polynomial, i.e. give the inverse Euler factor
with coefficients in reverse order. -/
def RightPoly (A : Points K) (v : F.V) (P : Polynomial ℤ) : Prop :=
  toC P = (A.euler (F.index v)).reverse

structure TownResult : Prop where
  finite (S d) : {L | Family F S d L}.Finite
  /-- Finite enumeration: try all roots in the algebraic closure. -/
  primitive (S d L) (h : Family F S d L) :
    let n := Module.finrank ℚ K * d
    let R := (NumberField.discr K).natAbs * ∏ v ∈ S, (F.p v).val
    let D := (n.factorial * R) ^ n.factorial
    ∃ P, Box n (2^n * (D+1) + 1) P ∧
      ∃ x : AlgebraicClosure K, Polynomial.aeval x P = 0 ∧
        IntermediateField.adjoin K {x} = L.1
  exists_cover (S d) : ∃ L, IsLeast {L | Cover F S d L} L
  /-- Capture the 3-division field, for use with the moment theorem
  to read characters. -/
  fixes3 (S A L) (ha : Points.IsAV A) (hs : Safe F S A) (h3 : Above F S 3)
      (hc : Cover F S (matrixBound A.dim 3) L) :
    ∀ σ, restr L σ = 1 → ∀ x : A.geom, (3 : ℕ) • x = 0 → A.act σ x = x

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
